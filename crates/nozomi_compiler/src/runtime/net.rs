
// ---- `Net`: sockets that don't block, and the system telling which
// of them can go on. `std/net.nz` holds a socket as a pointer to its `Socket`.

use std::io;
use std::mem::{ManuallyDrop, MaybeUninit};
use std::net::{SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::net::UnixStream;

const READ: usize = 0;
const WRITE: usize = 1;

pub struct Socket {
    file: ManuallyDrop<OwnedFd>,
    /// The file of a listener belongs to its `Listener`.
    closes: bool,
    /// An error of a UDP socket is about one datagram, and others still come.
    can_end: bool,
    /// The one at the other end.
    peer: Option<SocketAddr>,
    ends: [End; 2],
}
/// The `READ` or the `WRITE` side of a socket.
struct End {
    /// Is it worth trying? Only an event makes this true again.
    is_ready: Cell<bool>,
    /// There is no event after the one that said this.
    is_over: Cell<bool>,
    waiting: RefCell<Vec<Rc<Task>>>,
}

impl Drop for Socket {
    fn drop(&mut self) {
        // A thread that ends may have dropped its events already.
        let _ = EVENTS.try_with(|events| events.forget(self));

        if self.closes {
            // SAFETY: nothing uses it after this.
            unsafe { ManuallyDrop::drop(&mut self.file) }
        }
    }
}

impl Socket {
    /// The system tells about it until its file is closed. It stays at one
    /// place until then.
    fn new(file: OwnedFd, peer: Option<SocketAddr>, is_ready: bool) -> io::Result<Rc<Socket>> {
        Socket::watched(file, true, true, peer, is_ready, &[READ, WRITE])
    }
    fn watched(file: OwnedFd, closes: bool, can_end: bool, peer: Option<SocketAddr>, is_ready: bool, sides: &[usize]) -> io::Result<Rc<Socket>> {
        let file = ManuallyDrop::new(file);
        let end = || End { is_ready: Cell::new(is_ready), is_over: Cell::new(false), waiting: RefCell::default() };
        let socket = Rc::new(Socket { file, closes, can_end, peer, ends: [end(), end()] });
        EVENTS.with(|events| events.watch(&socket, sides))?;
        HERE.with(|h| h.look.set(Some(|time| EVENTS.with(|events| events.look(time)))));
        Ok(socket)
    }
    fn of_stream(stream: TcpStream, peer: Option<SocketAddr>, is_ready: bool) -> io::Result<Rc<Socket>> {
        stream.set_nonblocking(true)?;
        // Small messages leave at once. It fails if the other side is gone, which the
        // first use tells.
        let _ = stream.set_nodelay(true);
        Socket::new(stream.into(), peer, is_ready)
    }
    fn stream(&self) -> ManuallyDrop<TcpStream> { ManuallyDrop::new(unsafe { FromRawFd::from_raw_fd(self.file.as_raw_fd()) }) }
    /// SAFETY: the file is open as long as the `Socket`, and this doesn't close it.
    fn udp(&self) -> ManuallyDrop<UdpSocket> { ManuallyDrop::new(unsafe { FromRawFd::from_raw_fd(self.file.as_raw_fd()) }) }

    fn event(&self, side: usize, is_over: bool) {
        let end = &self.ends[side];
        end.is_ready.set(true);
        end.is_over.set(end.is_over.get() || is_over && self.can_end);
        end.waiting.take().iter().for_each(wake);
    }
    /// Waits until one of its ends may be ready.
    async fn ready(&self, side: usize) -> Result<(), Problem> { ready(&[&self.ends[side]]).await }
    /// Tries `work` whenever it can go on, until it has a result.
    async fn attempt<T>(&self, side: usize, mut work: impl FnMut() -> io::Result<T>) -> Result<T, Problem> {
        let limits = HERE.with(|h| h.limits.borrow().clone());

        loop {
            breathe().await;
            stopped(limits.stopped_before_trying().unwrap_or(DONE))?;
            self.ready(side).await?;

            match work() {
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => match side {
                    WRITE => self.is_full()?,
                    _ => self.is_empty(side),
                },
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                result => return result.map_err(Problem::from),
            }
        }
    }
    /// Nothing is left to do until the next event.
    fn is_empty(&self, side: usize) {
        let end = &self.ends[side];
        end.is_ready.set(end.is_over.get());
    }
    /// The next event is room to write.
    fn is_full(&self) -> io::Result<()> {
        self.is_empty(WRITE);
        EVENTS.with(|events| events.watch_room(self))
    }
}

/// Waits until one of these may be ready.
async fn ready(ends: &[&End]) -> Result<(), Problem> {
    if ends.iter().any(|end| end.is_ready.get()) {
        return Ok(());
    }

    HERE.with(|h| h.waiting_outside.set(h.waiting_outside.get() + 1));
    let why = pause(None, || {
        if ends.iter().any(|end| end.is_ready.get()) {
            return true;
        }

        let task = task();

        for end in ends {
            let mut waiting = end.waiting.borrow_mut();

            if !waiting.iter().any(|t| Rc::ptr_eq(t, &task)) {
                waiting.push(task.clone());
            }
        }

        false
    })
    .await;
    HERE.with(|h| h.waiting_outside.set(h.waiting_outside.get() - 1));
    stopped(why)
}

// ---- problems

/// A number that `std/net.nz` knows, and a text for the ones without a name.
struct Problem(u8, std::string::String);
impl From<io::Error> for Problem {
    fn from(e: io::Error) -> Self {
        let kind = match e.kind() {
            io::ErrorKind::ConnectionRefused => 3,
            io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionAborted => 4,
            io::ErrorKind::BrokenPipe | io::ErrorKind::NotConnected => 4,
            io::ErrorKind::AddrInUse => 5,
            _ => 7,
        };

        let text = e.to_string();
        Problem(kind, text.split(" (os error").next().unwrap_or(&text).to_lowercase())
    }
}
fn stopped(why: u8) -> Result<(), Problem> {
    if why == DONE { Ok(()) } else { Err(Problem(why, std::string::String::new())) }
}
thread_local! { static PROBLEM: RefCell<Problem> = const { RefCell::new(Problem(DONE, std::string::String::new())) }; }

/// The result for `std/net.nz`, which asks for the problem at once.
fn or_problem<T>(result: Result<T, Problem>, otherwise: T) -> T {
    result.unwrap_or_else(|problem| {
        PROBLEM.with(|p| *p.borrow_mut() = problem);
        otherwise
    })
}
fn given(result: Result<Rc<Socket>, Problem>) -> *mut u8 {
    or_problem(result.map(|s| Rc::into_raw(s).cast_mut().cast()), std::ptr::null_mut())
}
/// The caller has closed none of its sockets that it still uses.
fn socket(at: *mut u8) -> ManuallyDrop<Rc<Socket>> { ManuallyDrop::new(unsafe { Rc::from_raw(at.cast()) }) }

pub fn net_problem() -> u8 { PROBLEM.with(|p| p.borrow().0) }
pub fn net_message() -> String { PROBLEM.with(|p| p.borrow().1.clone().into()) }

// ---- what `std/net.nz` calls

/// All cores can share a listener. Each of them has a `Socket` for it,
/// from the first time it accepts.
struct Listener { socket: TcpListener, number: usize }
thread_local! { static LISTENERS: RefCell<Vec<(usize, Rc<Socket>)>> = const { RefCell::new(Vec::new()) }; }

/// `std/net.nz` has it as a number, which is where it is in memory.
fn listener(at: usize) -> &'static Listener { unsafe { &*(at as *const Listener) } }
pub fn net_listen(address: Str<'_>) -> usize {
    static MADE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let make = || {
        let socket = TcpListener::bind(address.0)?;
        socket.set_nonblocking(true)?;
        let number = MADE.fetch_add(1, Order::Relaxed);
        Ok(Box::into_raw(Box::new(Listener { socket, number })) as usize)
    };
    or_problem(make().map_err(|e| of_address(address.0, e)), 0)
}
pub fn net_listener_address(at: usize) -> String { shown(listener(at).socket.local_addr().ok()) }
pub fn net_stop_listening(at: usize) {
    let listener = unsafe { Box::from_raw(at as *mut Listener) };
    LISTENERS.with(|all| all.borrow_mut().retain(|l| l.0 != listener.number));
}
fn here(listener: &Listener) -> io::Result<Rc<Socket>> {
    LISTENERS.with(|all| {
        if let Some((_, socket)) = all.borrow().iter().find(|l| l.0 == listener.number) {
            return Ok(socket.clone());
        }

        let file = unsafe { OwnedFd::from_raw_fd(listener.socket.as_raw_fd()) };
        let socket = Socket::watched(file, false, true, None, true, &[READ, WRITE])?;
        all.borrow_mut().push((listener.number, socket.clone()));
        Ok(socket)
    })
}
pub async fn net_accept(at: usize) -> *mut u8 {
    let from = match here(listener(at)) {
        Ok(from) => from,
        Err(e) => return given(Err(e.into())),
    };

    let accepted = from.attempt(READ, || {
        let (stream, peer) = listener(at).socket.accept()?;
        Socket::of_stream(stream, Some(peer), true)
    });
    given(accepted.await)
}
pub async fn net_connect(address: Str<'_>) -> *mut u8 { given(connect(address.0).await) }
async fn connect(address: &str) -> Result<Rc<Socket>, Problem> {
    let mut why = Problem(6, std::string::String::new());

    for to in find(address).await? {
        match connect_to(to).await {
            Err(problem) if problem.0 > TIMED_OUT => why = problem,
            result => return result,
        }
    }

    Err(why)
}
async fn connect_to(to: SocketAddr) -> Result<Rc<Socket>, Problem> {
    let (stream, is_connected) = events::start_connecting(to)?;
    let socket = Socket::of_stream(stream, Some(to), is_connected)?;
    let limits = HERE.with(|h| h.limits.borrow().clone());
    stopped(limits.stopped().unwrap_or(DONE))?;
    socket.ready(WRITE).await?;

    if let Some(e) = socket.stream().take_error()? {
        return Err(e.into());
    }

    socket.ends[READ].is_ready.set(true);
    Ok(socket)
}
/// The addresses that a name stands for. Asking the system blocks, so another
/// thread does it, and closes its end of a pair of sockets when it is done.
async fn find(address: &str) -> Result<Vec<SocketAddr>, Problem> {
    if let Ok(known) = address.parse() {
        return Ok(vec![known]);
    }

    let (here, there) = UnixStream::pair()?;
    here.set_nonblocking(true)?;
    let here = Socket::new(here.into(), None, false)?;
    let name = address.to_string();
    let thread = std::thread::spawn(move || {
        let _there = there;
        std::net::ToSocketAddrs::to_socket_addrs(&name).map(|all| all.collect())
    });
    here.ready(READ).await?;
    let found = thread.join().unwrap_or_else(|_| Err(io::ErrorKind::Other.into()));
    found.map_err(|e| of_address(address, e))
}
fn of_address(address: &str, e: io::Error) -> Problem {
    let has_port = address.rsplit_once(':').is_some_and(|p| p.1.parse::<u16>().is_ok());

    match e.kind() {
        _ if !has_port => Problem(7, format!("`{address}` needs a port up to 65535, as in `example.org:80`")),
        io::ErrorKind::AddrInUse | io::ErrorKind::PermissionDenied | io::ErrorKind::AddrNotAvailable => e.into(),
        _ => Problem(6, std::string::String::new()),
    }
}

/// Fills `buffer` from its start with what has arrived.
pub async fn net_read(from: *mut u8, buffer: &mut Vector<u8>) -> bool {
    let from = socket(from);

    if buffer.f_block.f_size < 4096 {
        *buffer = super::vector_with_capacity(8192);
    }

    let (start, room) = (buffer.f_block.f_start.as_ptr(), buffer.f_block.f_size);
    buffer.f_count = 0;
    let count = from.attempt(READ, || match unsafe { read_file(from.file.as_raw_fd(), start, room) } {
        -1 => Err(io::Error::last_os_error()),
        count => Ok(count as usize),
    });
    let result = count.await.map(|count| {
        if count < room && count > 0 {
            from.is_empty(READ);
        }

        buffer.f_count = count;
        true
    });
    or_problem(result, false)
}
pub async fn net_write(to: *mut u8, bytes: List<'_, u8>) -> bool { or_problem(write(to, bytes.0).await, false) }
pub async fn net_write_text(to: *mut u8, text: Str<'_>) -> bool { or_problem(write(to, text.as_bytes()).await, false) }
async fn write(to: *mut u8, mut bytes: &[u8]) -> Result<bool, Problem> {
    let to = socket(to);

    while !bytes.is_empty() {
        let count = to.attempt(WRITE, || io::Write::write(&mut &*to.stream(), bytes)).await?;
        bytes = &bytes[count..];
    }

    Ok(true)
}
pub fn net_finish(at: *mut u8) -> bool {
    let result = socket(at).stream().shutdown(std::net::Shutdown::Write);
    or_problem(result.map(|()| true).map_err(Problem::from), false)
}
pub fn net_address(at: *mut u8) -> String { shown(socket(at).stream().local_addr().ok()) }
pub fn net_peer(at: *mut u8) -> String { shown(socket(at).peer) }
fn shown(address: Option<SocketAddr>) -> String { address.map_or_else(String::default, |a| a.to_string().into()) }
pub fn net_close(at: *mut u8) { drop(ManuallyDrop::into_inner(socket(at))) }

// ---- UDP

pub fn net_bind(address: Str<'_>) -> *mut u8 {
    let make = || {
        let socket = UdpSocket::bind(address.0)?;
        socket.set_nonblocking(true)?;
        Socket::watched(socket.into(), true, false, None, true, &[READ, WRITE])
    };
    given(make().map_err(|e| of_address(address.0, e)))
}
pub async fn net_connect_to(at: *mut u8, address: Str<'_>) -> bool {
    let at = socket(at);
    let connect = async {
        let to = reachable(&at, address.0).await?;
        at.attempt(WRITE, || at.udp().connect(to)).await
    };
    or_problem(connect.await.map(|()| true), false)
}
pub async fn net_send(from: *mut u8, bytes: List<'_, u8>) -> bool {
    let from = socket(from);
    or_problem(from.attempt(WRITE, || from.udp().send(bytes.0)).await.map(|_| true), false)
}
pub async fn net_send_to(from: *mut u8, bytes: List<'_, u8>, address: Str<'_>) -> bool {
    let from = socket(from);
    let send = async {
        let to = reachable(&from, address.0).await?;
        from.attempt(WRITE, || from.udp().send_to(bytes.0, to)).await
    };
    or_problem(send.await.map(|_| true), false)
}
/// The first address of a name that the socket can send to: IPv4 or IPv6, as its own.
async fn reachable(from: &Socket, address: &str) -> Result<SocketAddr, Problem> {
    if let Ok(known) = address.parse() {
        return Ok(known);
    }

    let own = from.udp().local_addr()?;
    let found = find(address).await?.into_iter().find(|a| a.is_ipv4() == own.is_ipv4());
    found.ok_or(Problem(6, std::string::String::new()))
}

pub async fn net_receive(at: *mut u8, buffer: &mut Vector<u8>) -> bool {
    or_problem(receive(at, buffer).await.map(|_| true), false)
}
/// Where it came from. This is empty if there was a problem.
pub async fn net_receive_from(at: *mut u8, buffer: &mut Vector<u8>) -> String {
    or_problem(receive(at, buffer).await.map(|from| shown(Some(from))), String::default())
}
/// The system cuts off what has no room. Every datagram fits in here, so a `buffer`
/// needs no more than what has arrived.
async fn receive(at: *mut u8, buffer: &mut Vector<u8>) -> Result<SocketAddr, Problem> {
    thread_local! { static ROOM: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) }; }
    let at = socket(at);
    let receive = || {
        ROOM.with_borrow_mut(|room| {
            room.resize(1 << 16, 0);
            let (count, from) = at.udp().recv_from(room)?;
            fill(buffer, &room[..count]);
            Ok(from)
        })
    };
    at.attempt(READ, receive).await
}
fn fill(buffer: &mut Vector<u8>, bytes: &[u8]) {
    if buffer.f_block.f_size < bytes.len() {
        *buffer = super::vector_with_capacity(bytes.len());
    }

    // SAFETY: `buffer` has room for `bytes`, and they aren't in it.
    unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), buffer.f_block.f_start.as_ptr(), bytes.len()) }
    buffer.f_count = bytes.len();
}

// ---- events

/// The queue is made at the first socket. If that fails, the next one tries again.
struct Events { queue: std::cell::OnceCell<OwnedFd> }
thread_local! { static EVENTS: Events = const { Events { queue: std::cell::OnceCell::new() } }; }

impl Events {
    fn queue(&self) -> io::Result<i32> {
        if self.queue.get().is_none() {
            let _ = self.queue.set(events::queue()?);
        }

        Ok(self.queue.get().expect("it was just made").as_raw_fd())
    }
    fn watch(&self, socket: &Rc<Socket>, sides: &[usize]) -> io::Result<()> {
        let has_room = socket.ends[WRITE].is_ready.get();
        events::watch(self.queue()?, socket.file.as_raw_fd(), Rc::as_ptr(socket), sides, has_room)
    }
    fn watch_room(&self, socket: &Socket) -> io::Result<()> { events::watch_room(self.queue()?, socket.file.as_raw_fd(), socket) }
    fn forget(&self, socket: &Socket) {
        if let Some(queue) = self.queue.get() {
            events::forget(queue.as_raw_fd(), socket.file.as_raw_fd());
        }
    }
    /// Waits this long for events, or until there is one, and wakes their
    /// tasks. A socket that is closed has no events, so all of these are there.
    fn look(&self, time: Option<Duration>) {
        let Some(queue) = self.queue.get() else { return };
        events::look(queue.as_raw_fd(), time, |socket, side, is_over| unsafe { &*socket }.event(side, is_over));
    }
}

fn checked(result: i32) -> io::Result<i32> { if result == -1 { Err(io::Error::last_os_error()) } else { Ok(result) } }

/// Reading is watched from the start, and an event comes only when something is
/// new, so waiting for it needs no call to the system. Writing is watched only
/// once there is no room, and for one event: here the system tells about room
/// again after each message that the other side reads, and wakes us for nothing.
#[cfg(target_os = "macos")]
mod events {
    use super::*;
    const FAMILY_V6: u8 = 30;
    const IN_PROGRESS: i32 = 36;
    const FOR_READ: i16 = -1;
    const FOR_WRITE: i16 = -2;
    const ADD_AND_CLEAR: u16 = 0x1 | 0x20;
    const ONCE: u16 = 0x10;
    const AT_END: u16 = 0x8000;

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct Event { file: usize, filter: i16, flags: u16, more: u32, data: isize, socket: *const Socket }
    #[repr(C)]
    struct Time { seconds: i64, nanos: i64 }

    unsafe extern "C" {
        fn kqueue() -> i32;
        fn kevent(queue: i32, new: *const Event, count: i32, out: *mut Event, room: i32, time: *const Time) -> i32;
    }

    pub fn queue() -> io::Result<OwnedFd> { checked(unsafe { kqueue() }).map(|q| unsafe { OwnedFd::from_raw_fd(q) }) }
    pub fn watch(queue: i32, file: i32, socket: *const Socket, sides: &[usize], has_room: bool) -> io::Result<()> {
        sides.iter().try_for_each(|side| match *side {
            READ => add(queue, file, FOR_READ, ADD_AND_CLEAR, socket),
            _ if has_room => Ok(()),
            _ => watch_room(queue, file, socket),
        })
    }
    /// The event comes at once if there is room by now.
    pub fn watch_room(queue: i32, file: i32, socket: *const Socket) -> io::Result<()> {
        add(queue, file, FOR_WRITE, ADD_AND_CLEAR | ONCE, socket)
    }
    fn add(queue: i32, file: i32, filter: i16, flags: u16, socket: *const Socket) -> io::Result<()> {
        let new = Event { file: file as usize, filter, flags, more: 0, data: 0, socket };
        checked(unsafe { kevent(queue, &new, 1, std::ptr::null_mut(), 0, std::ptr::null()) }).map(|_| ())
    }
    /// Closing the file does it.
    pub fn forget(_queue: i32, _file: i32) {}
    pub fn look(queue: i32, time: Option<Duration>, mut each: impl FnMut(*const Socket, usize, bool)) {
        let mut events = [const { MaybeUninit::<Event>::uninit() }; 256];
        let time = time.map(|t| Time { seconds: t.as_secs() as i64, nanos: t.subsec_nanos().into() });
        let time = time.as_ref().map_or(std::ptr::null(), std::ptr::from_ref);
        let count = unsafe { kevent(queue, std::ptr::null(), 0, events.as_mut_ptr().cast(), 256, time) };

        for e in &events[..count.max(0) as usize] {
            // SAFETY: the system has filled this many.
            let e = unsafe { e.assume_init_ref() };
            each(e.socket, if e.filter == FOR_READ { READ } else { WRITE }, e.flags & AT_END != 0);
        }
    }
    pub fn start_connecting(to: SocketAddr) -> io::Result<(TcpStream, bool)> { connect_with(to, FAMILY_V6, IN_PROGRESS, |size, family| [size, family]) }
}
#[cfg(any(target_os = "linux", target_os = "android"))]
mod events {
    use super::*;
    const FAMILY_V6: u8 = 10;
    const IN_PROGRESS: i32 = 115;
    const IN: u32 = 0x1;
    const OUT: u32 = 0x4;
    const ERROR: u32 = 0x8;
    const HANG_UP: u32 = 0x10;
    const PEER_DONE: u32 = 0x2000;
    const ONLY_NEW: u32 = 1 << 31;

    #[cfg_attr(target_arch = "x86_64", repr(C, packed))]
    #[cfg_attr(not(target_arch = "x86_64"), repr(C))]
    #[derive(Clone, Copy)]
    struct Event { what: u32, socket: u64 }

    unsafe extern "C" {
        fn epoll_create1(flags: i32) -> i32;
        fn epoll_ctl(queue: i32, todo: i32, file: i32, event: *mut Event) -> i32;
        fn epoll_wait(queue: i32, out: *mut Event, room: i32, millis: i32) -> i32;
    }

    pub fn queue() -> io::Result<OwnedFd> {
        checked(unsafe { epoll_create1(0x80000) }).map(|q| unsafe { OwnedFd::from_raw_fd(q) })
    }
    /// The side that a pipe doesn't have gives no events.
    pub fn watch(queue: i32, file: i32, socket: *const Socket, _sides: &[usize], _has_room: bool) -> io::Result<()> {
        let mut event = Event { what: IN | OUT | PEER_DONE | ONLY_NEW, socket: socket as u64 };
        checked(unsafe { epoll_ctl(queue, 1, file, &mut event) }).map(|_| ())
    }
    /// It is watched from the start: an event for room comes only after there was none.
    pub fn watch_room(_queue: i32, _file: i32, _socket: *const Socket) -> io::Result<()> { Ok(()) }
    /// Closing the file isn't enough: a program that another thread is starting may
    /// have a copy of it for a moment, and then events for it still come.
    pub fn forget(queue: i32, file: i32) {
        unsafe { epoll_ctl(queue, 2, file, std::ptr::null_mut()) };
    }
    pub fn look(queue: i32, time: Option<Duration>, mut each: impl FnMut(*const Socket, usize, bool)) {
        let mut events = [const { MaybeUninit::<Event>::uninit() }; 256];
        // Never too early.
        let millis = time.map_or(-1, |t| t.as_micros().div_ceil(1000).min(1 << 30) as i32);
        let count = unsafe { epoll_wait(queue, events.as_mut_ptr().cast(), 256, millis) };

        for e in &events[..count.max(0) as usize] {
            // SAFETY: the system has filled this many.
            let Event { what, socket } = unsafe { e.assume_init() };
            let is_over = what & (ERROR | HANG_UP) != 0;

            if is_over || what & (IN | PEER_DONE) != 0 {
                each(socket as *const Socket, READ, is_over || what & PEER_DONE != 0);
            }

            if is_over || what & OUT != 0 {
                each(socket as *const Socket, WRITE, is_over);
            }
        }
    }
    pub fn start_connecting(to: SocketAddr) -> io::Result<(TcpStream, bool)> { connect_with(to, FAMILY_V6, IN_PROGRESS, |_, family| [family, 0]) }
}
#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "android")))]
compile_error!("`Net` works only on macOS and Linux yet");

unsafe extern "C" {
    #[link_name = "read"]
    fn read_file(file: i32, to: *mut u8, size: usize) -> isize;
    #[link_name = "socket"]
    fn new_socket(family: i32, kind: i32, protocol: i32) -> i32;
    #[link_name = "connect"]
    fn start_connect(file: i32, address: *const u8, size: u32) -> i32;
    fn fcntl(file: i32, todo: i32, ...) -> i32;
}
/// Asks for a connection without waiting for it. Says if it is already there.
fn connect_with(to: SocketAddr, v6: u8, in_progress: i32, head: impl Fn(u8, u8) -> [u8; 2]) -> io::Result<(TcpStream, bool)> {
    // As the system wants it: `sockaddr_in` or `sockaddr_in6`.
    let mut address = [0; 28];
    address[2..4].copy_from_slice(&to.port().to_be_bytes());

    let (family, size) = match to {
        SocketAddr::V4(to) => {
            address[4..8].copy_from_slice(&to.ip().octets());
            (2, 16)
        }
        SocketAddr::V6(to) => {
            address[8..24].copy_from_slice(&to.ip().octets());
            address[24..].copy_from_slice(&to.scope_id().to_ne_bytes());
            (v6, 28)
        }
    };

    address[..2].copy_from_slice(&head(size, family));
    let file = checked(unsafe { new_socket(family.into(), 1, 0) })?;
    let stream = unsafe { TcpStream::from_raw_fd(file) };
    // Programs that this one starts don't get it.
    checked(unsafe { fcntl(file, 2, 1) })?;
    stream.set_nonblocking(true)?;

    match checked(unsafe { start_connect(file, address.as_ptr(), size.into()) }) {
        Ok(_) => Ok((stream, true)),
        Err(e) if e.raw_os_error() == Some(in_progress) => Ok((stream, false)),
        Err(e) => Err(e),
    }
}

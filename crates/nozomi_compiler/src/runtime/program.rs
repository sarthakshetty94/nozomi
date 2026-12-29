// ---- What only a program has: its output, its end and its command line

struct Out {
    text: Vec<u8>,
    terminal: Option<bool>,
}
/// Shared by all threads, so that lines stay whole.
static OUT: Mutex<Out> = Mutex::new(Out { text: Vec::new(), terminal: None });
fn flush_out(o: &mut Out) {
    write_out(o, b"", b"");
}
/// Writes what waits, and then a text that is too large to copy it there first.
fn write_out(o: &mut Out, text: &[u8], line_end: &[u8]) {
    let mut parts = [&o.text, text, line_end].map(std::io::IoSlice::new);
    let ok = write_parts(&mut parts).and_then(|_| std::io::stdout().flush());
    o.text.clear();

    if ok.is_err() {
        std::process::exit(1);
    }
}
/// All of them with one call of the system, if it takes that much at once.
fn write_parts(mut parts: &mut [std::io::IoSlice]) -> std::io::Result<()> {
    std::io::IoSlice::advance_slices(&mut parts, 0);

    while !parts.is_empty() {
        match std::io::stdout().write_vectored(parts) {
            Ok(0) => return Err(std::io::ErrorKind::WriteZero.into()),
            Ok(count) => std::io::IoSlice::advance_slices(&mut parts, count),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }

    Ok(())
}
pub fn flush() {
    let o = &mut *OUT.lock().unwrap();

    // Tasks do this each time they have to wait, and all threads need the lock. A Rust crate
    // prints without telling us.
    if crate::USES_CRATES || !o.text.is_empty() {
        flush_out(o);
    }
}
pub fn line() -> String {
    super::string_with_capacity(64)
}
pub fn print(text: String) {
    print_text(&text)
}
pub fn print_text(text: &str) {
    add_out(text.as_bytes(), b"\n")
}
pub fn print_bytes(bytes: &[u8]) {
    add_out(bytes, b"")
}
fn add_out(text: &[u8], line_end: &[u8]) {
    const FULL: usize = 1 << 16;
    let o = &mut *OUT.lock().unwrap();

    if o.text.len() + text.len() > FULL {
        return write_out(o, text, line_end);
    }

    o.text.extend_from_slice(text);
    o.text.extend_from_slice(line_end);

    if *o.terminal.get_or_insert_with(|| cfg!(miri) || std::io::IsTerminal::is_terminal(&std::io::stdout())) {
        flush_out(o);
    }
}
pub fn eprint(text: String) {
    flush();
    eprintln!("{}", &*text);
}
pub fn log(text: String) {
    flush();
    eprintln!("[log] {}", &*text);
}
/// How many times `Test.check` was called, and what it says about its input.
static CHECKS: Mutex<(usize, std::string::String)> = Mutex::new((0, std::string::String::new()));
/// `nozomi test` asks for something with the argument after the number of the test.
pub fn test_given() -> String {
    let mut checks = CHECKS.lock().unwrap();
    checks.0 += 1;

    match std::env::args().nth(2) {
        Some(asked) if crate::HIDDEN_ARGUMENTS == 3 => format!("{} {asked}", checks.0 - 1).into(),
        _ => String::new(),
    }
}
pub fn test_note(line: Str<'_>) {
    let note = &mut CHECKS.lock().unwrap().1;
    if line.0.is_empty() {
        note.clear()
    } else {
        note.push_str(line.0)
    }
}
struct Record {
    at: std::string::String,
    value: std::string::String,
    changed: bool,
    conflict: bool,
}
static RECORDS: Mutex<Vec<Record>> = Mutex::new(Vec::new());
fn is_promoting() -> bool {
    crate::HIDDEN_ARGUMENTS == 3 && std::env::args().nth(2).is_some_and(|a| a.split(' ').any(|w| w == "promote"))
}
fn flush_records() {
    let Ok(mut records) = RECORDS.try_lock() else { return };
    if records.is_empty() {
        return;
    }
    let mut err = std::io::stderr();
    let _ = writeln!(err, "\u{1}records {}", records.len());
    for r in records.drain(..) {
        let flag = if r.conflict {
            'X'
        } else if r.changed {
            '!'
        } else {
            '='
        };
        let _ = write!(err, "{flag} {} {}\n{}{}", r.at.len(), r.value.len(), r.at, r.value);
    }
}
pub fn test_record(value: Str<'_>, expected: Str<'_>, at: &str) {
    if is_promoting() {
        let mut records = RECORDS.lock().unwrap();
        let changed = value.0 != expected.0;
        if let Some(existing) = records.iter_mut().find(|r| r.at == at) {
            if existing.value != value.0 {
                existing.conflict = true;
            }
            if changed {
                existing.changed = true;
            }
        } else {
            records.push(Record { at: at.to_string(), value: value.0.to_string(), changed, conflict: false });
        }
        return;
    }
    if value.0 == expected.0 {
        return;
    }
    if crate::HIDDEN_ARGUMENTS == 3 {
        flush();
        let _ = write!(
            std::io::stderr(),
            "\u{1}record-diff {} {} {}\n{}{}{}",
            at.len(),
            expected.0.len(),
            value.0.len(),
            at,
            expected.0,
            value.0
        );
        if let Ok(checks) = CHECKS.try_lock() {
            let _ = write!(std::io::stderr(), "{}", checks.1);
        }
        std::process::exit(1)
    }
    stop(&format!("the recorded output changed\n  expected: {:?}\n  got:      {:?}", expected.0, value.0), at, "")
}
/// `more` is what a Rust crate adds, before the calls.
fn stop(message: &str, at: &str, more: &str) -> ! {
    // When several threads trap at once, only the first reports it.
    static FIRST: Mutex<()> = Mutex::new(());
    let _first = FIRST.lock().unwrap();
    flush();

    let place = if at.is_empty() { std::string::String::new() } else { format!("\n --> {at}") };
    // A panic here would call stop again while we hold FIRST.
    let _ = writeln!(std::io::stderr(), "error: {message}{place}{more}{}", calls::show(&calls::lines()));

    if let Ok(checks) = CHECKS.try_lock() {
        let _ = write!(std::io::stderr(), "{}", checks.1);
    }

    flush_records();
    std::process::exit(1)
}
pub fn fail(e: &impl Show) -> ! {
    flush();
    let mut s = String::new();
    e.display(&mut s);
    eprintln!("error: {}", &*s);
    flush_records();
    std::process::exit(1)
}
/// Run the program on a thread with a large stack, for deep recursion.
pub fn start(main: impl FnOnce() + Send + 'static) {
    let t = std::thread::Builder::new().name("main".into()).stack_size(1 << 30).spawn(move || {
        keep_blocks();

        if !cfg!(miri) {
            show_panics();
        }

        main();
        flush();
        flush_records();
    });

    if t.expect("cannot start the program's thread").join().is_err() {
        std::process::exit(101);
    }
}

// ---- the command line

/// For `Env.args`.
fn command_line() -> Vec<std::string::String> {
    std::env::args().skip(crate::HIDDEN_ARGUMENTS).collect()
}
/// A program without parameters does no more with its arguments, and is smaller
/// for it.
pub fn check_arguments() {
    if let Some(arg) = std::env::args_os().skip(1).find(|arg| arg.to_str().is_none()) {
        eprintln!("error: the argument {arg:?} isn't valid UTF-8");
        std::process::exit(2)
    }
}
pub struct Args {
    usage: &'static str,
    positional: std::vec::IntoIter<std::string::String>,
    flags: Vec<(std::string::String, Option<std::string::String>)>,
}
impl Args {
    pub fn read<const HAS_FLAGS: bool>(texts: &arguments::Texts<'static>, flags: &[arguments::Flag]) -> Args {
        check_arguments();

        let given = match arguments::read::<HAS_FLAGS>(texts, flags, std::env::args().skip(1).collect()) {
            Ok(given) => given,
            Err(stop) if stop.is_help => {
                write_out(&mut OUT.lock().unwrap(), stop.text.as_bytes(), b"\n");
                std::process::exit(0)
            }
            Err(stop) => {
                eprintln!("{}", stop.text);
                std::process::exit(2)
            }
        };

        Args { usage: texts.usage, positional: given.positional.into_iter(), flags: given.flags }
    }
    fn stop(&self, message: &str) -> ! {
        if !message.is_empty() {
            eprintln!("{message}");
        }

        eprintln!("{}", self.usage);
        std::process::exit(2)
    }
    fn parse<T: FromArg>(&self, text: &str) -> T {
        T::from_arg(text).unwrap_or_else(|| self.stop(&format!("`{text}` is not {}", T::WHAT)))
    }
    pub fn positional<T: FromArg>(&mut self) -> T {
        match self.positional.next() {
            Some(x) => self.parse(&x),
            None => self.stop(""),
        }
    }
    /// Every argument that is left, for a `Vector` parameter.
    pub fn rest<T: FromArg>(&mut self) -> Vector<T> {
        let texts: Vec<_> = self.positional.by_ref().collect();
        texts.iter().map(|x| self.parse(x)).collect()
    }
    pub fn flag<T: FromArg>(&mut self, name: &str) -> Option<T> {
        let (_, v) = self.flags.iter().rev().find(|f| f.0 == name)?;
        Some(self.parse(v.as_deref().unwrap_or("true")))
    }
    pub fn required<T: FromArg>(&mut self, name: &str) -> T {
        self.flag(name).unwrap_or_else(|| self.stop(""))
    }
}
pub trait FromArg: Sized {
    const WHAT: &'static str;
    fn from_arg(s: &str) -> Option<Self>;
}
macro_rules! from_arg { ($what:literal: $($t:ty)*) => { $(impl FromArg for $t {
    const WHAT: &'static str = $what;
    fn from_arg(s: &str) -> Option<Self> { s.parse().ok() }
})* } }
from_arg!("a whole number": i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 usize isize);
from_arg!("a character": char);
from_arg!("a number": f32 f64);
from_arg!("`true` or `false`": bool);
impl FromArg for String {
    const WHAT: &'static str = "text";
    fn from_arg(s: &str) -> Option<Self> {
        Some(std::string::String::from(s).into())
    }
}

/// See `library.rs`. An error ends a program, so nothing has to catch it.
struct EndsHere;
fn with_panics(job: &(dyn Fn() + Sync), run: impl FnOnce(&(dyn Fn() + Sync))) {
    run(job)
}

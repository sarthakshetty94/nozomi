//! `Fs`, `Path`, `Env` and `Process`, and scripts that start with `#!`. Each
//! program must do the same in `nozomi run` and when it is built.

use std::ffi::OsStr;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const NOZOMI: &str = env!("CARGO_BIN_EXE_nozomi");

/// A new folder for one test, which is gone afterwards.
struct Folder(PathBuf);
impl Folder {
    fn new(name: &str) -> Folder {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("system-{name}-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        Folder(path)
    }
}
impl Drop for Folder {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

/// Runs a program both ways, each in a folder of its own that `prepare` fills,
/// and gives what it printed.
fn both(name: &str, source: &str, prepare: impl Fn(&Path), start: impl Fn(&mut Command) -> Output) -> Output {
    let folder = Folder::new(name);
    let file = folder.0.join("main.nz");
    std::fs::write(&file, source).unwrap();
    let program = folder.0.join("program");
    let built = Command::new(NOZOMI).arg("build").arg(&file).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let mut outputs = [("run", NOZOMI.as_ref()), ("built", program.as_path())].map(|(way, command)| {
        let work = folder.0.join(way);
        std::fs::create_dir(&work).unwrap();
        prepare(&work);
        let mut command = Command::new(command);
        command.current_dir(&work);

        if way == "run" {
            command.arg("run").arg(&file);
        }

        start(&mut command)
    });
    let [run, built] = &mut outputs;
    assert_eq!(said(run), said(built), "`nozomi run` and the built program differ");
    assert_eq!(run.status.code(), built.status.code());
    let [run, _] = outputs;
    run
}
fn said(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}
fn works(name: &str, source: &str, prepare: impl Fn(&Path)) -> String {
    let out = both(name, source, prepare, |command| command.output().unwrap());
    assert!(out.status.success(), "{}", said(&out));
    said(&out)
}

/// The names have a space, an `é`, an emoji, and what a shell would read.
const FILES: &str = r##"
let main () =
  let folder = "my files/é 🎉"
  try Fs.mkdir_all folder
  try Fs.mkdir_all folder
  let file = Path.join folder "a $b 'c' *.txt"
  assert !(Fs.exists file)
  try Fs.write &file "one"
  try Fs.write &file "two"
  assert try Fs.read &file == "two"
  assert Fs.exists &file && Fs.is_file &file && !(Fs.is_dir &file)
  assert Fs.is_dir folder && !(Fs.is_file folder)

  let empty = Path.join folder "empty"
  try Fs.write &empty ""
  assert try Fs.read &empty == ""
  assert (try Fs.read_bytes &empty).is_empty

  let bytes: Vector<u8> = [0, 255, 10, 13, 200, 0]
  let binary = Path.join folder "binary"
  try Fs.write_bytes &binary &bytes
  assert try Fs.read_bytes &binary == bytes
  let mut longer = try Fs.read_bytes &binary
  longer.push 7
  assert longer.len == 7 && longer[..6] == bytes
  assert Fs.read(&binary).is_err

  let copy = Path.join folder "copy"
  try Fs.write &copy "something longer that is overwritten"
  try Fs.copy &binary &copy
  assert try Fs.read_bytes &copy == bytes
  assert (Fs.copy &copy &copy).is_err
  assert try Fs.read_bytes &copy == bytes

  try Fs.rename &copy &empty
  assert !(Fs.exists &copy)
  assert try Fs.read_bytes &empty == bytes

  try Fs.mkdir_all (Path.join folder "Z")
  for entry in try Fs.read_dir folder
    assert entry.path == Path.join folder entry.name
    print "#{entry.name}|#{entry.is_file} #{entry.is_dir} #{entry.is_link}"

  assert (Fs.remove "my files").is_err
  assert (try Fs.read_dir folder).len == 4
  for entry in try Fs.read_dir folder
    try Fs.remove entry.path
  assert (try Fs.read_dir folder).is_empty
  try Fs.remove folder
  assert !(Fs.exists folder)
"##;

#[test]
fn files_and_folders() {
    let shown = works("files", FILES, |_| {});
    assert_eq!(
        shown,
        "Z|false true false\na $b 'c' *.txt|true false false\nbinary|true false false\nempty|true false false\n"
    );
}

const FILE_ERRORS: &str = r##"
let show name (result: Result<(), Io.Error>) =
  match result with
    | Ok _ -> print "#{name}: fine"
    | Err why -> print "#{name}: #{why}"

let main () =
  let nothing: Vector<u8> = []
  show "read" (Fs.read "gone" |> .map (fun _ -> ()))
  show "write" (Fs.write "gone/file" "x")
  show "read_bytes" (Fs.read_bytes "gone" |> .map (fun _ -> ()))
  show "read_bytes of a folder" (Fs.read_bytes "folder" |> .map (fun _ -> ()))
  show "write_bytes" (Fs.write_bytes "folder" &nothing)
  show "read_dir" (Fs.read_dir "gone" |> .map (fun _ -> ()))
  show "read_dir of a file" (Fs.read_dir "file" |> .map (fun _ -> ()))
  show "mkdir_all" (Fs.mkdir_all "file/folder")
  show "remove" (Fs.remove "gone")
  show "remove of a full folder" (Fs.remove "folder")
  show "rename" (Fs.rename "gone" "new")
  show "copy" (Fs.copy "gone" "new")
  show "copy of a folder" (Fs.copy "folder" "new")
  show "canonicalize" (Path.canonicalize "gone" |> .map (fun _ -> ()))
  show "set_current_dir" (Env.set_current_dir "file")
  show "an empty path" (Fs.remove "")
  show "a zero" (Fs.remove "a\0b")
  assert try Fs.read "folder/kept" == "kept"
"##;

#[test]
fn errors_name_the_path() {
    let shown = works("file-errors", FILE_ERRORS, |work| {
        std::fs::create_dir(work.join("folder")).unwrap();
        std::fs::write(work.join("folder/kept"), "kept").unwrap();
        std::fs::write(work.join("file"), "").unwrap();
    });
    // The rest of each line is what the system says, and Linux and macOS have
    // other words for some of it.
    let starts = [
        "read: gone: No such file or directory",
        "write: gone/file: No such file or directory",
        "read_bytes: gone: No such file or directory",
        "read_bytes of a folder: folder: Is a directory",
        "write_bytes: folder: Is a directory",
        "read_dir: gone: No such file or directory",
        "read_dir of a file: file: Not a directory",
        "mkdir_all: file/folder: Not a directory",
        "remove: gone: No such file or directory",
        "remove of a full folder: folder: Directory not empty",
        "rename: gone to new: No such file or directory",
        "copy: gone to new: No such file or directory",
        "copy of a folder: folder to new: ",
        "canonicalize: gone: No such file or directory",
        "set_current_dir: file: Not a directory",
        "an empty path: an empty path: No such file or directory",
        "a zero: a\0b: ",
    ];
    assert_eq!(shown.lines().count(), starts.len(), "{shown}");

    for (line, start) in shown.lines().zip(starts) {
        assert!(line.starts_with(start), "{line:?} should start with {start:?}");
    }
}

/// One file with short lines, one with a line that is longer than a part and no line
/// break at its end, and what can go wrong.
const PARTS: &str = r##"
let count_lines (path: &String) : Result<(usize, usize, usize), Io.Error> =
  let mut file = try Fs.open path
  let mut part = ""
  let (mut parts, mut lines, mut size) = (0, 0, 0)

  while true
    let text = try file.read &mut part
    break if text.is_empty
    parts += 1
    size += text.len
    assert text.ends_with "\n" || size == (try Fs.read path).len
    for line in text.lines
      assert line.starts_with "é" && line.ends_with "."
      lines += 1

  // It stays at the end.
  assert (try file.read &mut part).is_empty
  Ok (parts, lines, size)

let main () =
  let mut text = ""
  let count: u32 = 20000
  for i in 0..count
    text.push_str "é#{i}.\n"
  try Fs.write "short" text
  let (parts, lines, size) = try count_lines "short"
  print "#{parts > 1} #{lines} #{size == text.len}"

  let long = "é".repeat 100000
  try Fs.write "long" "é.\né#{long}.\né."
  let (_, lines, size) = try count_lines "long"
  print "#{lines} #{size}"

  try Fs.write "empty" ""
  print "#{try count_lines "empty":?}"

  // The memory that was given is the most that one read gives.
  let mut file = try Fs.open "short"
  let mut part = "é".repeat 100000
  print "#{(try file.read &mut part).len > 100000}"
  let mut bytes: Vector<u8> = Vector.with_capacity 200000
  let mut all = part.bytes.clone
  while true
    let more = try file.read_bytes &mut bytes
    break if more.is_empty
    all.extend more.clone
  print "#{all == text.bytes}"

  let start: Vector<u8> = [104, 105, 10, 255, 10]
  try Fs.write_bytes "binary" start
  let mut file = try Fs.open "binary"
  if let Err why = file.read &mut part then print "read: #{why}"
  print "#{part.is_empty}"
  let mut file = try Fs.open "binary"
  print "#{try file.read_bytes &mut bytes:?}"
  if let Err why = Fs.open "gone" then print "open: #{why}"
  let mut folder = try Fs.open "."
  if let Err why = folder.read &mut part then print "a folder: #{why}"

  // More files than may be open at once.
  let count: u32 = 3000
  for i in 0..count
    let mut file = try Fs.open "short"
    if i % 1000 == 0 then print ((try file.read &mut part).len > 100000)
"##;

#[test]
fn a_file_in_parts() {
    let shown = works("parts", PARTS, |_| {});
    let expected = "\
true 20000 true
3 200011
(0, 0, 0)
true
true
read: binary: stream did not contain valid UTF-8
true
[104, 105, 10, 255, 10]
open: gone: No such file or directory (os error 2)
a folder: .: Is a directory (os error 21)
true
true
true
";
    assert_eq!(shown, expected);
}

/// Ranges next to each other have each line once, wherever the cuts are: in a character, at
/// a line break, or in a line that is longer than a range.
const RANGES: &str = r##"
let lines_of (path: &String) (range: Range<u64>) : Result<String, Io.Error> =
  let mut file = try Fs.open_range path range
  let (mut part, mut all) = ("", "")
  while true
    let text = try file.read &mut part
    break if text.is_empty
    all.push_str text
  Ok all

let bytes_of (path: &String) (range: Range<u64>) : Result<Vector<u8>, Io.Error> =
  let mut file = try Fs.open_range path range
  let (mut part, mut all): (Vector<u8>, Vector<u8>) = ([], [])
  while true
    let bytes = try file.read_bytes &mut part
    break if bytes.is_empty
    all.extend bytes.clone
  Ok all

let byte_lines_of (path: &String) (range: Range<u64>) : Result<Vector<u8>, Io.Error> =
  let mut file = try Fs.open_range path range
  let (mut part, mut all): (Vector<u8>, Vector<u8>) = ([], [])
  let mut is_whole = true
  while true
    let lines = try file.read_byte_lines &mut part
    break if lines.is_empty
    // Only the last line of the file may have no end.
    assert is_whole
    is_whole = lines.last == Some 10
    all.extend lines.clone
  Ok all

let test (path: &String) (text: &String) (size: u64) : Result<(), Io.Error> =
  try Fs.write path text
  let (mut all, mut found): (String, u32) = ("", 0)
  let mut start: u64 = 0
  while start < u64.from text.len + size
    let lines = try lines_of path (start..start + size)
    let bytes = try bytes_of path (start..start + size)
    assert lines.bytes == bytes
    assert bytes == try byte_lines_of path (start..start + size)
    if !lines.is_empty then found += 1
    all.push_str lines
    start += size
  print "#{all == text} #{found}"
  Ok ()

let main () =
  for size in [1, 2, 3, 5, 7, 100]
    try test "short" "é\n\nab\n東京 1\n#{"é".repeat 30}\n\nend" size
  try test "ends" "a\nbc\n" 2

  let mut many = ""
  let count: u32 = 60000
  for i in 0..count
    many.push_str "é#{i}\n"
  for size in [131072, 131073, 200000, 10000000]
    try test "many" many size
  let long = "é".repeat 200000
  for size in [100000, 300000]
    try test "long" "a\n#{long}\nb\n#{long}" size

  try Fs.write "few" "a\nb\nc\n"
  print "#{try lines_of "few" (2..4):?} #{try lines_of "few" (1..4):?} #{try lines_of "few" (3..3):?}"
  print "#{try lines_of "few" (6..9):?} #{try lines_of "few" (1000..u64.MAX):?} #{try lines_of "few" (0..u64.MAX):?}"
  try Fs.write_bytes "binary" [255, 10, 254]
  print "#{try byte_lines_of "binary" (0..9):?} #{try byte_lines_of "binary" (1..9):?}"
  if let Err why = lines_of "binary" (0..9) then print "read: #{why}"
  if let Err why = Fs.open_range "gone" (0..9) then print "open: #{why}"
"##;

#[test]
fn a_file_in_ranges() {
    let shown = works("ranges", RANGES, |_| {});
    let expected = r#"true 7
true 7
true 6
true 4
true 4
true 1
true 2
true 4
true 4
true 3
true 1
true 2
true 2
"b\n" "b\n" ""
"" "" "a\nb\nc\n"
[255, 10, 254] [254]
read: binary: stream did not contain valid UTF-8
open: gone: No such file or directory (os error 2)
"#;
    assert_eq!(shown, expected);
}

/// A file that is written in parts, more than what waits in memory at once.
const WRITER: &str = r##"
let write_lines (path: &String) (count: u32) : Result<(), Io.Error> =
  let mut file = try Fs.create path
  for i in 0..count
    try file.write "é#{i}\n"
  // The rest goes out here, without a `flush`.
  Ok ()

let main () =
  try Fs.write "lines" "something that is there already"
  try write_lines "lines" 50000
  let text = try Fs.read "lines"
  print "#{text.lines.count} #{text.starts_with "é0\né1\n"} #{text.ends_with "é49999\n"}"

  let mut file = try Fs.create "mixed"
  assert (try Fs.read "mixed").is_empty
  try file.write 1.5
  let bytes: Vector<u8> = [32, 0, 255, 10]
  try file.write_bytes bytes
  assert (try Fs.read_bytes "mixed").is_empty
  try file.flush
  try file.flush
  print "#{try Fs.read_bytes "mixed":?}"
  let large = "x".repeat 200000
  try file.write large
  try file.write 'c'
  try file.flush
  print (try Fs.metadata "mixed").size

  // Two at once, each with its own file.
  let mut files = [try Fs.create "a", try Fs.create "b"]
  try files[0].write "file 0"
  try files[1].write "file 1"
  _ = files.pop
  print (try Fs.read "b")
  try files[0].flush
  print (try Fs.read "a")

  if let Err why = Fs.create "gone/file" then print "create: #{why}"
  if let Err why = Fs.create "." then print "create: #{why}"

  // More files than may be open at once.
  let count: u32 = 3000
  for i in 0..count
    let mut file = try Fs.create "again"
    try file.write i
  print (try Fs.read "again")
"##;

#[test]
fn a_file_written_in_parts() {
    let shown = works("writer", WRITER, |_| {});
    let expected = "\
50000 true true
[49, 46, 53, 32, 0, 255, 10]
200008
file 1
file 0
create: gone/file: No such file or directory (os error 2)
create: .: Is a directory (os error 21)
2999
";
    assert_eq!(shown, expected);
}

/// The second run shows what the first one left in the file.
#[test]
fn a_program_that_stops_writes_no_more() {
    let source = "
let main () =
  if let Ok text = Fs.read \"file\" then return Ok (print \"#{text:?}\")
  let mut file = try Fs.create \"file\"
  try file.write \"flushed\"
  try file.flush
  try file.write \"waits\"
  assert (try Fs.read \"file\").is_empty
";
    let out = both(
        "stops",
        source,
        |_| {},
        |command| {
            assert_eq!(command.output().unwrap().status.code(), Some(1));
            command.output().unwrap()
        },
    );
    assert_eq!(said(&out), "\"flushed\"\n");
}

/// The system takes nothing for this file, as on a full disk.
#[test]
#[cfg(target_os = "linux")]
fn a_full_disk() {
    let source = "
let main () =
  let mut file = try Fs.create \"/dev/full\"
  try file.write \"waits\"
  if let Err why = file.flush then print why
  if let Err why = Fs.append \"/dev/full\" \"x\" then print why
";
    let shown = works("full", source, |_| {});
    assert_eq!(shown, "/dev/full: No space left on device (os error 28)\n".repeat(2));
}

const APPEND: &str = r##"
let main () =
  let last: u32 = 3
  for i in 1..=last
    try Fs.append "events.log" "event #{i}\n"
  try Fs.append "events.log" 4.5
  let bytes: Vector<u8> = [10, 195, 169]
  try Fs.append_bytes "events.log" bytes
  print (try Fs.read "events.log")

  if let Err why = Fs.append "gone/file" "x" then print why
  if let Err why = Fs.append_bytes "." bytes then print why
"##;

#[test]
fn text_at_the_end_of_a_file() {
    let expected = "event 1\nevent 2\nevent 3\n4.5\né\n\
gone/file: No such file or directory (os error 2)\n.: Is a directory (os error 21)\n";
    assert_eq!(works("append", APPEND, |_| {}), expected);
}

const METADATA: &str = r##"
use Nozomi.Time

let show (path: &String) =
  match Fs.metadata path with
    | Ok info ->
      let size = if info.is_dir then "" else "#{info.size} "
      print "#{path}: #{size}#{info.is_file} #{info.is_dir} #{info.is_link}"
    | Err why -> print why

let main () =
  for path in ["file", "folder", "to_file", "to_folder", "to_nothing", "gone", ""]
    show path

  print (try Fs.metadata "file").modified
  let file = try Fs.metadata "file"
  print (try Fs.metadata "to_file" == { file with is_link: true })

  let before = Time.unix_millis
  try Fs.write "new" "now"
  let age = (try Fs.metadata "new").modified - before
  print (age.abs < 60000)
"##;

#[test]
fn what_the_system_knows_about_a_file() {
    let shown = works("metadata", METADATA, |work| {
        std::fs::write(work.join("file"), "12345").unwrap();
        let time = std::time::UNIX_EPOCH + std::time::Duration::from_millis(1_234_567_890_987);
        std::fs::File::options().append(true).open(work.join("file")).unwrap().set_modified(time).unwrap();
        std::fs::create_dir(work.join("folder")).unwrap();
        symlink("file", work.join("to_file")).unwrap();
        symlink("folder", work.join("to_folder")).unwrap();
        symlink("gone", work.join("to_nothing")).unwrap();
    });
    let expected = "file: 5 true false false
folder: false true false
to_file: 5 true false true
to_folder: false true true
to_nothing: No such file or directory (os error 2)
gone: No such file or directory (os error 2)
an empty path: No such file or directory (os error 2)
1234567890987
true
true
";
    assert_eq!(shown, expected);
}

const REMOVE_ALL: &str = r##"
let main () =
  try Fs.mkdir_all "tmp/out/deep"
  try Fs.write "tmp/out/deep/file" "x"
  try Fs.write "tmp/out/file" "x"
  assert (Fs.remove "tmp/out").is_err
  try Fs.remove_all "tmp/out"
  print "#{Fs.exists "tmp/out"} #{Fs.exists "tmp"}"

  // Only the links are gone.
  try Fs.remove_all "with_links"
  print "#{Fs.exists "with_links"} #{try Fs.read "kept/file"}"
  try Fs.remove_all "to_kept/"
  print "#{Fs.exists "to_kept"} #{try Fs.read "kept/file"}"

  try Fs.remove_all "file"
  print (Fs.exists "file")
  for path in ["gone", "gone/", ""]
    if let Err why = Fs.remove_all path then print why
"##;

#[test]
fn a_folder_with_everything_in_it() {
    let shown = works("remove-all", REMOVE_ALL, |work| {
        for folder in ["kept", "with_links"] {
            std::fs::create_dir(work.join(folder)).unwrap();
        }

        std::fs::write(work.join("kept/file"), "kept").unwrap();
        std::fs::write(work.join("file"), "text").unwrap();
        symlink("../kept", work.join("with_links/folder")).unwrap();
        symlink("../kept/file", work.join("with_links/file")).unwrap();
        symlink("kept", work.join("to_kept")).unwrap();
    });
    let expected = "\
false true
false kept
false kept
false
gone: No such file or directory (os error 2)
gone/: No such file or directory (os error 2)
an empty path: No such file or directory (os error 2)
";
    assert_eq!(shown, expected);
}

/// Small texts wait for each other, and a large one goes out right after them.
const LARGE_TEXTS: &str = r##"
let main () =
  let count: u32 = 400
  let large = "é".repeat 40000

  for i in 0..count
    print i
    if i % 100 == 0 then print large
    print ("x".repeat 700)
    print ""

  // Up to the end of the memory where they wait, and one more.
  let sizes: Vector<usize> = [65534, 65535, 65536, 65537]
  for size in sizes
    print ("y".repeat size)
    print ""
"##;

#[test]
fn large_texts_stay_in_order() {
    let mut expected = String::new();

    for i in 0..400 {
        expected += &format!("{i}\n");

        if i % 100 == 0 {
            expected += &format!("{}\n", "é".repeat(40000));
        }

        expected += &format!("{}\n\n", "x".repeat(700));
    }

    for size in 65534..65538 {
        expected += &format!("{}\n\n", "y".repeat(size));
    }

    assert!(works("large", LARGE_TEXTS, |_| {}) == expected);
}

/// The second `try` has another kind of error than the first.
#[test]
fn main_passes_on_any_error() {
    let start = |command: &mut Command| command.output().unwrap();

    for (name, source) in [
        ("main", "let main () =\n  let n: u32 = try \"12\".parse\n  print n\n  print (try Fs.read \"gone\")\n"),
        ("script", "let n: u32 = try \"12\".parse\nprint n\nprint (try Fs.read \"gone\")\n"),
        ("async", "let async main () =\n  let n: u32 = try \"12\".parse\n  print n\n  print (try Fs.read \"gone\")\n"),
    ] {
        let out = both(&format!("any-error-{name}"), source, |_| (), start);
        assert_eq!(out.status.code(), Some(1), "{name}");
        assert!(said(&out).contains("12\n"), "{name}: {}", said(&out));
        assert!(said(&out).contains("error: gone: No such file"), "{name}: {}", said(&out));
    }
}

#[test]
fn a_file_that_may_not_be_read() {
    let source = r##"
let main () =
  print (Fs.read "secret").is_err
  let Err why = Fs.read_bytes "secret" else return
  print why
"##;
    let is_root = std::cell::Cell::new(false);
    let shown = works("permission", source, |work| {
        let file = work.join("secret");
        std::fs::write(&file, "x").unwrap();
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0)).unwrap();
        is_root.set(std::fs::read(&file).is_ok());
    });

    // `root` may read everything.
    if !is_root.get() {
        assert!(shown.starts_with("true\nsecret: Permission denied"), "{shown}");
    }
}

const LINKS: &str = r##"
let main () =
  for entry in try Fs.read_dir "."
    print "#{entry.name} #{entry.is_file} #{entry.is_dir} #{entry.is_link} #{Fs.exists entry.path}"
  assert Fs.is_dir "to_folder" && Fs.is_file "to_file"

  try Fs.remove "to_folder/"
  try Fs.remove "to_empty/"
  try Fs.remove "to_file"
  try Fs.remove "to_nothing"
  assert (Fs.remove "file/").is_err
  assert try Fs.read "folder/kept" == "kept"
  assert Fs.is_dir "empty" && Fs.is_file "file"

  assert (Fs.copy "file" "same_file").is_err
  assert try Fs.read "file" == "text"

  assert try Path.canonicalize "circle/circle/./kept" == try Path.canonicalize "folder/../folder/kept"
"##;

#[test]
fn links_are_not_followed_by_accident() {
    let shown = works("links", LINKS, |work| {
        std::fs::create_dir(work.join("folder")).unwrap();
        std::fs::create_dir(work.join("empty")).unwrap();
        std::fs::write(work.join("folder/kept"), "kept").unwrap();
        std::fs::write(work.join("file"), "text").unwrap();
        std::fs::hard_link(work.join("file"), work.join("same_file")).unwrap();
        symlink("folder", work.join("to_folder")).unwrap();
        symlink("empty", work.join("to_empty")).unwrap();
        symlink("file", work.join("to_file")).unwrap();
        symlink("gone", work.join("to_nothing")).unwrap();
        symlink("folder", work.join("circle")).unwrap();
        symlink("../folder", work.join("folder/circle")).unwrap();
    });
    let expected = "circle false false true true
empty false true false true
file true false false true
folder false true false true
same_file true false false true
to_empty false false true true
to_file false false true true
to_folder false false true true
to_nothing false false true false
";
    assert_eq!(shown, expected);
}

#[test]
fn a_name_that_is_not_utf_8() {
    let source = "let main () =\n  let Err why = Fs.read_dir \".\" else return print \"none\"\n  print why\n";
    let is_there = std::cell::Cell::new(false);
    let shown = works("odd-name", source, |work| {
        // macOS refuses such a name.
        is_there.set(std::fs::write(work.join(OsStr::from_bytes(b"caf\xe9")), "").is_ok());
    });
    let expected = if is_there.get() { ".: the name \"caf\\xE9\" isn't valid UTF-8\n" } else { "none\n" };
    assert_eq!(shown, expected);
}

/// `odd` is a link with a plain name to a folder without one.
const ODD_FOLDER: &str = r##"
let show (why: Io.Error) =
  let text = "#{why}"
  let parts = text.split "/"
  print "#{parts[0]} … #{parts[parts.len - 1]}"

let main () =
  if !(Fs.exists "odd") then
    print "none"
    return Ok ()

  let Err why = Path.canonicalize "odd" else return Ok (print "it has a name")
  show why
  try Fs.write "odd/file" "found"
  try Env.set_current_dir "odd"
  let Err why = Env.current_dir else return Ok (print "it has a name")
  show why
  let text = try Fs.read "file"
  print text
"##;

#[test]
fn a_folder_whose_name_is_not_utf_8() {
    let is_there = std::cell::Cell::new(false);
    let shown = works("odd-folder", ODD_FOLDER, |work| {
        let name = OsStr::from_bytes(b"caf\xe9");
        // macOS refuses such a name.
        is_there.set(std::fs::create_dir(work.join(name)).is_ok());

        if is_there.get() {
            symlink(name, work.join("odd")).unwrap();
        }
    });
    let why = "the path \" … caf\\xE9\" isn't valid UTF-8\n";
    let expected = if is_there.get() { format!("{why}{why}found\n") } else { "none\n".into() };
    assert_eq!(shown, expected);
}

/// Every text of up to six of these characters, in `Path` and in Rust.
#[test]
fn paths_have_the_parts_that_rust_gives_them() {
    let source = r##"
let main () =
  for path in Io.read_all.split "\n"
    print "#{Path.parent path:?} #{Path.file_name path:?} #{Path.stem path:?} #{Path.extension path:?}"
    print "#{Path.join path "b/c"} #{Path.join path "/b"} #{Path.join path ""} #{Path.join "a" path}"
"##;
    let mut paths = vec![String::new()];
    let mut last = paths.clone();

    for _ in 0..6 {
        last = last.iter().flat_map(|path| ["a", ".", "/"].map(|c| format!("{path}{c}"))).collect();
        paths.extend(last.clone());
    }

    paths.extend(["é/🎉.tar.gz", "my files/a b.txt", "/usr/bin/env", ".gitignore"].map(String::from));
    let input = paths.join("\n");
    let out = both(
        "paths",
        source,
        |_| {},
        |command| {
            let mut child =
                command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
            child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
            child.wait_with_output().unwrap()
        },
    );
    let shown = said(&out);
    let mut lines = shown.lines();

    for path in &paths {
        let of = Path::new(path);
        let part = |part: Option<&OsStr>| part.map(|p| p.to_str().unwrap().to_string());
        let parts = [of.parent().map(Path::as_os_str), of.file_name(), of.file_stem(), of.extension()].map(part);
        let expected = parts.map(|p| p.map_or("None".into(), |p| format!("Some {p:?}"))).join(" ");
        assert_eq!(lines.next(), Some(expected.as_str()), "{path:?}");
        let joined = [of.join("b/c"), of.join("/b"), of.join(""), Path::new("a").join(path)];
        let expected = joined.map(|p| p.to_str().unwrap().to_string()).join(" ");
        assert_eq!(lines.next(), Some(expected.as_str()), "{path:?}");
    }

    assert_eq!(lines.next(), None);
}

const ENVIRONMENT: &str = r##"
let main () =
  print "#{Env.args:?}"
  print "#{Env.get "PLAIN":?} #{Env.get "EMPTY":?} #{Env.get "GONE":?} #{Env.get "ODD":?} #{Env.get "A=B":?} #{Env.get "":?}"
  let vars = Env.vars
  assert vars.get "PLAIN" == Some &"é 🎉"
  assert !(vars.contains_key "ODD")
  let names = vars.keys
  let mut sorted = names.clone
  sorted.sort
  assert names == sorted

  let before = try Env.current_dir
  try Fs.mkdir_all "inside/é"
  try Env.set_current_dir "inside/é"
  assert try Env.current_dir == Path.join before "inside/é"
  try Fs.write "here" "x"
  assert Fs.is_file (Path.join before "inside/é/here")
"##;

#[test]
fn the_environment() {
    let start = |command: &mut Command| {
        command.args(["two words", "--flag", "é🎉", "", "--help", "*"]);
        command.env("PLAIN", "é 🎉").env("EMPTY", "").env("ODD", OsStr::from_bytes(b"\xff")).env_remove("GONE");
        command.output().unwrap()
    };
    let out = both("environment", ENVIRONMENT, |_| {}, start);
    let expected = r#"["two words", "--flag", "é🎉", "", "--help", "*"]
Some "é 🎉" Some "" None None None None
"#;
    assert_eq!(said(&out), expected);
    assert!(out.status.success());
}

#[test]
fn an_argument_that_is_not_utf_8() {
    let start = |command: &mut Command| command.arg("fine").arg(OsStr::from_bytes(b"caf\xe9")).output().unwrap();
    let out = both("odd-argument", "let main () = print \"#{Env.args:?}\"\n", |_| {}, start);
    assert_eq!(said(&out), "error: the argument \"caf\\xE9\" isn't valid UTF-8\n");
    assert_eq!(out.status.code(), Some(2));
}

const PROCESSES: &str = r##"
let show (result: Result<String, Io.Error>) =
  match result with
    | Ok text -> print "ok #{text:?}"
    | Err why -> print "error #{why}"

let shell script = Process.run "sh" ["-c", script]

let main () =
  // No shell reads these.
  show (Process.read "printf" ["%s|", "a b", "$HOME", "; echo bad", "*", "'", "é🎉", ""])
  show (Process.read "sh" ["-c", "echo out; echo why >&2; exit 3"])
  show (Process.read "false" [])
  show (Process.read "sh" ["-c", "kill -9 $$"])
  show (Process.read "sh" ["-c", "printf '\\377'"])

  let output = try shell "echo out; echo why >&2; exit 3"
  print "#{output:?} #{output.is_ok}"
  let killed = try shell "kill -9 $$"
  print "#{killed.code:?} #{killed.signal:?} #{killed.is_ok}"
  assert (try shell "true").is_ok

  // More than a pipe holds, on both at once.
  let long = "i=0; while [ $i -lt 20000 ]; do echo 0123456789; echo 0123456789 >&2; i=$((i+1)); done"
  let output = try shell long
  print "#{output.stdout.len} #{output.stderr.len}"
  let input = "0123456789".repeat 50000
  assert try Process.read "cat" [] ~input:&input == input
  // It doesn't read what it gets.
  show (Process.read "true" [] ~input:&input)
  // And without input there is nothing to wait for.
  show (Process.read "cat" [])

  try Fs.mkdir_all "a folder"
  let here = try Process.read "pwd" ["-P"] ~dir:"a folder"
  assert here.trim == try Path.canonicalize "a folder"
  show (Process.read "sh" ["-c", "echo $FIRST, $SECOND, $KEPT"] ~env:[("FIRST", "a b"), ("SECOND", "$HOME")])

  show (Process.read "true" [] ~env:[("A=B", "c")])
  show (Process.read "true" [] ~dir:"a file")
"##;

#[test]
fn other_programs() {
    let start = |command: &mut Command| command.env("KEPT", "kept").output().unwrap();
    let out = both("processes", PROCESSES, |work| std::fs::write(work.join("a file"), "").unwrap(), start);
    let expected = r#"ok "a b|$HOME|; echo bad|*|'|é🎉||"
error `sh` ended with code 3: why
error `false` ended with code 1
error `sh` was ended by signal 9
error `sh` printed something that isn't valid UTF-8
Output { code: Some 3, signal: None, stdout: "out\n", stderr: "why\n" } false
None Some 9 false
220000 220000
ok ""
ok ""
ok "a b, $HOME, kept\n"
error `A=B` can't be the name of a variable
error a file: this isn't a folder
"#;
    assert_eq!(said(&out), expected);
}

const RAW_OUTPUT: &str = r##"
let main () =
  let output = try Process.run_bytes "sh" ["-c", "printf '\\377\\000a'; printf '\\376' >&2; exit 3"]
  print "#{output:?} #{output.is_ok}"

  let mut all: Vector<u8> = (0..255).map (fun n -> n)
  all.push 255
  let same = try Process.run_bytes "cat" [] ~input:all
  assert same.is_ok && same.stdout == all
  let Err why = Process.run_bytes "no-such-program" [] else return Ok ()
  print ("#{why}".starts_with "cannot run `no-such-program`: ")
"##;

#[test]
fn raw_output_of_other_programs() {
    let out = both("raw-output", RAW_OUTPUT, |_| {}, |command| command.output().unwrap());
    let expected = "RawOutput { code: Some 3, signal: None, stdout: [255, 0, 97], stderr: [254] } false\ntrue\n";
    assert_eq!(said(&out), expected);
}

const RUNNING: &str = r##"
let shell script = Process.start "sh" ["-c", script]

let async go () : Result<(), Error> =
  try await Time.sleep (millis 20)
  print "go"
  try Fs.write "go" ""
  Ok ()

/// It ends only because the other task still runs while it waits for a line.
let async side_by_side () : Result<(), Error> =
  let mut waiting = try shell "until [ -e go ]; do sleep 0.01; done; echo gone"

  await Task.scope fun tasks ->
    tasks.spawn go
    print "#{try await waiting.read_line:?}"
    Ok ()

let async main () : Result<(), Error> =
  let mut lines = try shell "echo one; echo why >&2; echo; printf 'é two\\r\\n'; printf three; exit 3"
  print "#{try await lines.read_line:?} #{try await lines.read_line:?}"
  print "#{try await lines.read_line:?} #{try await lines.read_line:?} #{try await lines.read_line:?}"
  print "#{try await lines.wait:?}"

  // The rest, and a second time there is nothing left.
  let mut rest = try shell "echo one; echo two; echo three"
  print "#{try await rest.read_line:?} #{(try await rest.wait).stdout:?} #{try await rest.wait:?}"

  try await side_by_side

  // More than a pipe holds, in all three at once.
  let input = "0123456789\n".repeat 50000
  let mut copy = try Process.start "sh" ["-c", "tee /dev/stderr"] ~input:input
  let output = try await copy.wait
  assert output.stdout == input && output.stderr == input
  let mut copy = try Process.start "cat" [] ~input:input
  let mut count = 0u32
  while (try await copy.read_line).is_some
    count += 1
  print count
  // It doesn't read what it gets.
  let mut deaf = try Process.start "true" [] ~input:input
  assert (try await deaf.wait).is_ok

  // A deadline doesn't end the program, and loses nothing.
  let mut slow = try shell "echo begin; printf half; until [ -e on ]; do sleep 0.01; done; echo ' line'"
  print "#{try await slow.read_line:?} #{await within (millis 100) slow.read_line:?}"
  try Fs.write "on" ""
  print "#{try await slow.read_line:?}"

  // A program that it has started keeps the pipes, and nobody waits for that one.
  let start = Time.now
  let mut parent = try shell "sleep 30 & echo parent"
  print "#{(try await parent.wait).stdout:?} #{try await parent.read_line:?}"
  let mut endless = try shell "echo begin; while true; do sleep 30; done"
  print "#{try await endless.read_line:?}"
  try await endless.kill
  try await endless.kill
  print "#{try await endless.wait:?}"
  let mut loud = try shell "yes"
  print "#{try await loud.read_line:?}"
  try await loud.kill
  assert start.elapsed < secs 20

  let mut odd = try shell "printf '\\377\\n'; echo fine"
  match await odd.read_line with
    | Err why -> print "#{why} #{try await odd.read_line:?}"
    | Ok line -> print "#{line:?}"

  // The end of its scope ends it.
  let mut left = try shell "echo $$; sleep 30"
  let id = (try await left.read_line).unwrap
  drop left
  print (try Process.run "kill" ["-0", id]).is_ok

  let Err why = Process.start "no-such-program" [] else return Ok ()
  print ("#{why}".starts_with "cannot run `no-such-program`: ")
  let Err why = Process.start "true" [] ~dir:"gone" else return Ok ()
  print ("#{why}".starts_with "gone: ")
  Ok ()
"##;

#[test]
fn programs_that_run_next_to_the_tasks() {
    let out = both("running", RUNNING, |_| {}, |command| command.output().unwrap());
    let expected = r#"Some "one" Some ""
Some "é two" Some "three" None
Output { code: Some 3, signal: None, stdout: "", stderr: "why\n" }
Some "one" "two\nthree\n" Output { code: Some 0, signal: None, stdout: "", stderr: "" }
go
Some "gone"
50000
Some "begin" Err (Stopped TimedOut)
Some "half line"
"parent\n" None
Some "begin"
Output { code: None, signal: Some 9, stdout: "", stderr: "" }
Some "y"
`sh` printed something that isn't valid UTF-8 Some "fine"
false
true
true
"#;
    assert_eq!(said(&out), expected);
}

#[test]
fn a_program_that_is_not_there() {
    let source = r##"
let main () =
  for (program, folder) in [("no-such-program", "."), ("true", "gone"), ("", ".")]
    let Err why = Process.run program [] ~dir:folder else continue
    print why
"##;
    let shown = works("no-program", source, |_| {});
    let lines: Vec<&str> = shown.lines().collect();
    assert_eq!(lines.len(), 3, "{shown}");
    assert!(lines[0].starts_with("cannot run `no-such-program`: No such file or directory"), "{shown}");
    assert!(lines[1].starts_with("gone: No such file or directory"), "{shown}");
    assert!(lines[2].starts_with("cannot run ``: "), "{shown}");
}

/// The program prints into the file that the one it starts adds to.
#[test]
fn what_was_printed_comes_first() {
    let source = "let main () =
  print \"before\"
  _ = try Process.read \"sh\" [\"-c\", \"echo child >> log\"]
  print \"after\"
";
    let start = |command: &mut Command| {
        let log = command.get_current_dir().unwrap().join("log");
        let file = std::fs::File::options().create(true).append(true).open(&log).unwrap();
        let mut out = command.stdout(file).output().unwrap();
        out.stdout = std::fs::read(log).unwrap();
        out
    };
    assert_eq!(said(&both("order", source, |_| {}, start)), "before\nchild\nafter\n");
}

/// The system starts `examples/todos.nz`, which `/usr/bin/env` gives to the
/// `nozomi` in the `PATH`.
#[test]
fn a_script_that_the_system_starts() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let own = Path::new(NOZOMI).parent().unwrap().to_path_buf();
    let path = std::env::var_os("PATH").unwrap();
    let path = std::env::join_paths([own].into_iter().chain(std::env::split_paths(&path))).unwrap();
    let out = Command::new("./examples/todos.nz")
        .arg("examples/todos_input")
        .env("PATH", path)
        .current_dir(root)
        .output()
        .unwrap();
    assert_eq!(said(&out), include_str!("../../../examples/todos.out"));
}

/// Also in the folder of a project, where other arguments are for its own `main`.
#[test]
fn a_script_needs_no_ending() {
    let folder = Folder::new("script-name");
    let file = |name: &str, text: &str| std::fs::write(folder.0.join(name), text).unwrap();
    let run =
        |args: &[&str]| said(&Command::new(NOZOMI).arg("run").args(args).current_dir(&folder.0).output().unwrap());
    file("package.toml", "[package]\nname = \"words\"\n");
    std::fs::create_dir_all(folder.0.join("src")).unwrap();
    file("src/main.nz", "let main (word: String) = print \"main #{word}\"\n");
    file("hello", "#!/usr/bin/env -S nozomi run\nlet main (word: String) = print \"hello #{word}\"\n");
    file("other", "#!/bin/sh\necho no\n");
    assert_eq!(run(&["hello", "you"]), "hello you\n");
    assert_eq!(run(&["other"]), "main other\n");
    assert_eq!(run(&["--", "hello"]), "main hello\n");
}

/// An error after the first line is where it is in the file.
#[test]
fn errors_in_a_script_have_the_right_place() {
    let folder = Folder::new("script");
    let file = folder.0.join("script.nz");
    let script = |rest: &str| std::fs::write(&file, format!("#!/usr/bin/env -S nozomi run\n{rest}")).unwrap();
    let nozomi = |command: &str| said(&Command::new(NOZOMI).arg(command).arg(&file).output().unwrap());
    script("let main () = print nme\n");

    for command in ["run", "check"] {
        let shown = nozomi(command);
        assert!(shown.contains("script.nz:2:21\n") && shown.contains("2 | let main () = print nme"), "{shown}");
    }

    script("\n#!/bin/sh\nlet main () = print 1.5\n");
    assert!(nozomi("run").contains("script.nz:3:"), "only the first line is special");
    // What `nozomi fix` adds at the top comes after it.
    script("let main () =\n  let mut heap = Heap.new\n  heap.push \"a\"\n  print heap.len\n");
    nozomi("fix");
    let fixed = std::fs::read_to_string(&file).unwrap();
    assert!(fixed.starts_with("#!/usr/bin/env -S nozomi run\n\nuse Nozomi.Heap\n"), "{fixed}");
    assert_eq!(nozomi("run"), "1\n");
}

/// The system gives memory that is 0 already, and only counts what a program then writes. So 2 GB
/// of zeros take hardly any, for every type whose 0 has no bits set.
#[test]
fn a_vector_of_zeros_takes_memory_only_where_it_is_written() {
    let folder = Folder::new("zeros");
    let (file, program) = (folder.0.join("main.nz"), folder.0.join("program"));
    let source = r##"
let zeros<T: Clone> (count: usize) (zero: T) : Vector<T> = Vector.filled count zero

let main () =
  let mut bytes: Vector<u8> = zeros 400_000_000 0
  let numbers: Vector<i64> = Vector.filled 50_000_000 0
  let halves: Vector<f64> = Vector.filled 50_000_000 0.0
  let flags = Vector.filled 400_000_000 false
  let letters = Vector.filled 100_000_000 '\0'
  bytes[123_456_789] = 7
  print "#{bytes[123_456_789]} #{bytes[399_999_999]} #{numbers[49_999_999]} #{halves[1]} #{flags[5]} #{letters[9] == '\0'}"
  let _ = Io.read_line
"##;
    std::fs::write(&file, source).unwrap();
    let built = Command::new(NOZOMI).arg("build").arg(&file).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success(), "{}", said(&built));

    let mut child = Command::new(&program).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
    let used = Command::new("ps").args(["-o", "rss=", "-p", &child.id().to_string()]).output().unwrap();
    child.stdin.take().unwrap().write_all(b"\n").unwrap();
    assert!(child.wait().unwrap().success());
    assert_eq!(line, "7 0 0 0.0 false true\n");
    let kilobytes: u64 = said(&used).trim().parse().unwrap();
    assert!(kilobytes < 50_000, "{kilobytes} KB");
}

/// What a task prints is out before it waits, also if other threads print and wait meanwhile.
/// The program goes on once this test has seen all lines.
#[test]
fn a_task_that_waits_has_written_its_lines() {
    let source = r##"
let main () =
  par for i in 0..4u32
    for round in 0..200u32
      print "#{i} #{round}"
      _ = await Time.sleep (Time.micros 1)

    let mut rounds: u32 = 0

    while !(Fs.exists "seen")
      _ = await Time.sleep (Time.millis 5)
      rounds += 1

      if rounds == 4000 then
        print "nobody has seen the lines"
        break
"##;
    let folder = std::cell::RefCell::new(PathBuf::new());
    let start = |command: &mut Command| {
        let mut child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let mut out = BufReader::new(child.stdout.take().unwrap()).lines().map(Result::unwrap);
        let mut lines: Vec<String> = out.by_ref().take(4 * 200).collect();
        std::fs::write(folder.borrow().join("seen"), "").unwrap();
        lines.extend(out);
        lines.sort();
        Output { stdout: lines.join("\n").into_bytes(), ..child.wait_with_output().unwrap() }
    };
    let mut expected: Vec<String> = (0..4).flat_map(|i| (0..200).map(move |round| format!("{i} {round}"))).collect();
    expected.sort();
    let out = both("waits", source, |work| *folder.borrow_mut() = work.to_path_buf(), start);
    assert_eq!(said(&out), expected.join("\n"));
}

/// The program of issue #253: only the suffix says what `f` takes.
#[test]
fn a_suffix_gives_a_parameter_its_type() {
    let source =
        "let dog f =\n  for x in 0..10u8\n    f x\n\nlet main () =\n  dog fun x -> print \"#{x} #{x +% 250}\"\n";
    let expected: String = (0..10u8).map(|x| format!("{x} {}\n", x.wrapping_add(250))).collect();
    assert_eq!(works("suffix", source, |_| ()), expected);
}

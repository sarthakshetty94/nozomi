# Using Rust Crates

List a crate in `package.toml`, next to your program:

```toml
[package]
name = "ids"

[rust]
regex = "1"
```

`nozomi add regex` does that too, with the newest version.

Then use it as if it were written in Nozomi:

```fsharp
use Rust.regex.Regex

/// Finds every `id=…` in a text, with the `regex` crate.
let find_ids (text: &String) : Result<Vector<String>, Error> =
  let pattern = try Regex.new r"id=(\d+)"
  let mut ids = Vector.new

  for found in pattern.captures_iter text
    if let Some id = found.get 1 then ids.push id.as_str

  Ok ids
```

What goes under `[rust]` is what Cargo has under `[dependencies]`. A
`package.lock` keeps the versions. Types, borrows and errors are checked as in
the rest of the program.

## Your Own Crates

A crate doesn't have to be on crates.io. Give the folder of one that you or your team
wrote, starting from `package.toml`:

```toml
[rust]
orders = { path = "../crates/orders" }
prices = { path = "../crates/prices", features = ["euro"] }
```

[examples/shop](../examples/shop) is a Cargo workspace with a crate, and next to it a
command-line tool in Nozomi that uses the crate's struct, enum and errors.

- After a change in the crate, `nozomi run`, `build` and `check` use the new one, and
  editors show what no longer fits. What didn't change isn't built again.
- The crate can take its version, edition and dependencies from its workspace, and
  have features and a build script.
- If two crates share a type, such as a `Price` that `orders` gives back, list both.
- Only a library can be used. A crate with only a `src/main.rs` needs a `src/lib.rs` too.

Nozomi builds the crates in `target/nozomi`, next to `package.toml`. It changes nothing
in the workspace, neither its `Cargo.lock` nor its `target`. So three things are separate:

- The versions of other crates. Nozomi picks its own, and keeps them in `package.lock`.
  To start with those of the workspace, copy its `Cargo.lock` to `package.lock`.
- `[profile]` and `[patch]` in the `Cargo.toml` of the workspace. They don't count here.
- The members. Cargo wants a `Cargo.toml` in each folder that `members = ["crates/*"]`
  finds, so put the Nozomi program somewhere else, or name it under `exclude`.

## Traits

A Rust trait brings its methods to Nozomi's own types: after
`use Rust.rand.seq.SliceRandom`, a Vector can `cards.shuffle &mut rng`.

With `rayon = "1"`, a Vector can give its items to a parallel iterator:

```fsharp
use Rust.rayon.prelude.*

let main () =
  let xs: Vector<i32> = [1, 2, 3]
  let total: i32 = xs.into_par_iter.sum
  print total
```

`for_each` and `reduce` work too. A callback that can run on several threads
can't change a captured variable or share an `Rc` or `Cell`. A parallel `map` that stores
its callback in the iterator is still unsupported.

The threads of a `par for`, and a Rust function that starts threads, can share a value of a
Rust crate if Rust allows it, also in a `Mutex` or a Map. An `Rc` stays on its thread, and a
`Cell` needs a `Mutex` around it: `nozomi check` says so.

## Examples

These programs run in the crate tests. The versions are the ones tried.

| Crate | Example |
| --- | --- |
| ureq 3.6 | [Send a GET and read the body](../tests/rust-crates/http/main.nz) over HTTP on the same machine, with default features off |
| blake3 1.8 | [Hash bytes and get the hex text](../tests/rust-crates/digest/main.nz) as a String |
| rayon 1.12 | [Sum a Vector and call a function for each item](../tests/rust-crates/parallel.nz) |
| itertools 0.14 | [Interleave two Vectors](../tests/rust-crates/interleave/main.nz) |
| serde 1, serde_json 1 | [Turn a struct into JSON and back](../tests/rust-crates/attributes/main.nz) |
| clap 4 | [Read the command line](../tests/rust-crates/attributes/cli.nz) into a struct |
| rusqlite 0.37 | [Keep notes in an SQLite database](../tests/rust-crates/database/main.nz), with the `bundled` feature |
| ratatui 0.29 | [Draw a box with text](../tests/rust-crates/screen/main.nz) |
| nalgebra 0.34 | [Calculate with vectors and a matrix](../tests/rust-crates/vectors/main.nz) |
| rand 0.9 | [Roll dice and shuffle cards](../tests/rust-crates/dice/main.nz) |
| indexmap 2 | [Fill a set that keeps its order](../tests/rust-crates/ordered/main.nz) |
| ignore 0.4 | [Find the rule that ignores a file](../tests/rust-crates/ignored/main.nz) |
| url 2 | [Take a URL apart](../tests/rust-crates/links/main.nz) |

rusqlite takes the values of a query as a list that is written out, `[id, count]`,
or as a tuple when their types differ, `(name, 2.5)`. For a list whose length isn't
known, use its `params_from_iter`.

Other examples tried include `chrono` 0.4 (`Utc.now`), `uuid` 1.30 (`new_v4`
with the `v4` feature), `walkdir` 2.5 (iterating over paths), `base64` 0.22 (`STANDARD.encode`) and `tempfile` 3.27 (write, seek and read). For the
last one, import `Rust.std.io.Write`, `Read`, `Seek` and `SeekFrom`.

In a generic Rust call such as `Rust.serde_json.to_string`, a Map becomes a
`HashMap` and a Set becomes a `HashSet`. Their order can change. A Rust
function that takes either of them by mutable reference is unsupported.

## Types That Borrow

What a Rust type has in its brackets counts, with the `&`s in it. The
`Match<&Glob>` of `ignore` borrows from the rules it came from, so those have to
stay as they are while it is used:

```fsharp
use Rust.ignore.Match
use Rust.ignore.gitignore.{Gitignore, Glob}

let find (rules: &Gitignore) (name: &String) : Match<&Glob> = rules.matched name false
```

A `Match<Glob>` is another type, and neither can be turned into the other. In such
brackets, `String` is Rust's own `String`, `&String` is a `&str`, and `&Vector<T>`
is a `&[T]`. Rust has more kinds of text and lists, such as `Cow<str>`, `PathBuf` and
`&std::string::String`. Nozomi has no name for a type with one of those in its brackets.
Use such a value in the function that gets it, or take out what is in it.

A type parameter with a default is written only if a field or a variant has it: the
`S` of `url`'s `Host<S = String>`, but not the hasher of an `IndexMap`.

## Derives

A struct or an enum gets a Rust derive by its path. Here is JSON, with
`serde = { version = "1", features = ["derive"] }` and `serde_json = "1"`:

```fsharp
use Rust.serde_json.{from_str, to_string}

struct User deriving Rust.serde.Serialize, Rust.serde.Deserialize
  name: String
  tags: Vector<String>
  boss: User?

let main () =
  let ada = User { name: "ada", tags: ["math"], boss: None }
  let bob = User { name: "bob", tags: [], boss: Some ada }
  let text = try to_string bob
  print text
  let back: User = try from_str text
  print back.boss.unwrap.name
```

It works with Nozomi's own String, Vector and Map: Rust gets a twin of the type,
with its own ones in it. The derived trait's functions are there too, so a struct
that derives `Rust.clap.Parser` can read the command line with `Args.parse`.

The attributes of a derive go above the type, a field or a variant, one to a line.
Rust gets them as they are, and the `///` comments too, which `clap` shows for `--help`:

```fsharp
use Rust.clap.Parser

/// Copies files.
#[command(version)]
struct Args deriving Rust.clap.Parser
  /// Show each file.
  #[arg(short, long)]
  verbose: bool
  /// How many to copy at once.
  #[arg(long, default_value_t = 4)]
  jobs: u32
  files: Vector<String>

let main () =
  let args = Args.parse
  print "#{args.jobs} #{args.files:?}"
```

A type can only have the attributes that its own derives know. `version`, `about` and
`author` of `clap` come from `[package]` in `package.toml`. What an attribute names is
Rust's: `#[serde(skip_serializing_if = "Option::is_none")]` works, and
`#[serde(default = "make")]` can't find a Nozomi function `make`. A named field of a
variant with an attribute has a line of its own:

```fsharp
#[serde(tag = "kind")]
enum Shape deriving Rust.serde.Serialize
  | Circle {
      #[serde(rename = "r")]
      radius: f64,
    }
  | Empty
```

## Rust's Own Library

Rust's own library is there too, without a `package.toml`. Nozomi reads it from
its source, which `rustup component add rust-src` installs, and which the Rust that
Nozomi downloads has:

```fsharp
use Rust.std.thread.spawn

let main () =
  let names = ["ada", "bob"]
  let count = spawn move fun () -> names.len
  print "#{count.join |> .unwrap}"
```

## Calling Nozomi From Rust

A Rust project can use code in Nozomi as a crate. Write a `.nzi` file next to the `.nz`,
which lists what Rust can use:

```fsharp
/// Prices for a shop.

struct Item
  name: String
  cents: u64

/// The price of all of them.
val total : &Vector<Item> -> u64
val find : &Vector<Item> -> &String -> Item?
```

Then make a crate of it, in a folder that gives it its name:

```sh
nozomi build --crate pricing.nz -o ../pricing
```

A Cargo project lists it like any other, `pricing = { path = "../pricing" }`, and calls it:

```rust
let items = vec![pricing::Item { name: "tea".into(), cents: 250 }];
let sum = pricing::total(&items);
```

These are the functions that Rust sees, with the comments of the `.nzi`:

```rust
/// The price of all of them.
pub fn total(items: &[Item]) -> u64
pub fn find(items: &[Item], name: &str) -> Option<Item>
```

The crate is ordinary Rust, so who uses it needs no Nozomi. [examples/shop](../examples/shop)
has one in a Cargo workspace, next to a Rust program that uses it.

- **Commit the crate** if others build the project. The files are the same each time, and
  have no path of your computer in them. Changes in them are lost, so change the `.nz`.
- **In CI**, add `--check` to the same command. It writes nothing, and fails when the crate is
  older than the `.nz`. A new version of Nozomi can write other files too: make the crate
  again after an update.
- **Its version** is that of the `package.toml`, or `0.1.0` without one. Crates under
  `[rust]` that the code uses are in its `Cargo.toml` too.
- **To rebuild automatically in Cargo** when you edit Nozomi and Rust side by side, generate
  the crate once and put a `build.rs` in the crate's folder. `--depfile <path>` writes a
  Makefile-style list of every `.nz`, `.nzi` and `package.toml` that was read (also when the
  build fails, so Cargo runs again after a fix), and unchanged files aren't rewritten:

```rust
use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let nozomi = env::var_os("NOZOMI").unwrap_or_else(|| "nozomi".into());
    let depfile = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("pricing.d");
    println!("cargo::rerun-if-env-changed=NOZOMI");

    let status = Command::new(&nozomi)
        .args(["build", "--crate", "../../pricing/pricing.nz", "-o", ".", "--depfile"])
        .arg(&depfile)
        .status()
        .unwrap_or_else(|e| {
            panic!(
                "cannot run `{}` ({e}): install Nozomi or set NOZOMI to its path",
                PathBuf::from(&nozomi).display()
            )
        });

    if let Ok(deps) = std::fs::read_to_string(&depfile) {
        emit_deps(&deps);
    }
    if !status.success() {
        panic!("`nozomi build --crate` failed");
    }
}

fn emit_deps(deps: &str) {
    let Some((_, list)) = deps.split_once(": ") else { return };
    let mut path = String::new();
    let mut chars = list.trim_end().chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' if matches!(chars.peek(), Some(' ' | '#')) => path.push(chars.next().unwrap()),
            '$' if chars.peek() == Some(&'$') => {
                chars.next();
                path.push('$');
            }
            ' ' => {
                if !path.is_empty() {
                    println!("cargo::rerun-if-changed={path}");
                    path.clear();
                }
            }
            c => path.push(c),
        }
    }
    if !path.is_empty() {
        println!("cargo::rerun-if-changed={path}");
    }
}
```

### What Rust Can Use

| In the `.nzi` | In Rust |
| --- | --- |
| Numbers, `bool`, `char`, `()`, tuples | The same |
| `String`, `Vector<T>`, `T?`, `Result<T, E>` | `String`, `Vec<T>`, `Option<T>`, `Result<T, E>` |
| `Map<K, V>`, `Set<T>` | `HashMap<K, V>`, `HashSet<T>` of `std::collections` |
| `Error` | A type `Error` of the crate, for `?` and `Box<dyn Error>`. `Error::new("no tea")` makes one |
| `&String`, `&Vector<T>`, `&Item` | `&str`, `&[T]`, `&Item`. A small type with `deriving Copy` is given by value |
| `&mut Vector<T>`, `&mut Item` | `&mut Vec<T>`, `&mut Item` |
| `(&Item -> bool)`, a function as an argument | `impl Fn(&Item) -> bool + Sync` |
| `&mut (&Item -> ())`, one that may change things | `impl FnMut(&Item)`. A `par for` can't call it |
| A struct or an enum that the `.nzi` shows, also generic (`struct Grid<T>`) | The same, with public fields. `deriving Eq` is `PartialEq` and `Eq`, and so on. All have `Debug` |
| `struct Counter`, without its fields | A struct with private fields. Rust has the value that Nozomi works with, so `&Counter` and `&mut Counter` copy nothing. It can hold what Rust can't have, such as functions |
| `impl Order` with `val` methods (`&self`, `&mut self`, `self`, or associated) | `impl Order { pub fn … }` |
| `impl Display for Problem` | `Display`, with the same text. If a function can fail with it, `std::error::Error` too |
| `impl Eq for Word`, and `Ord` or `Default` | `PartialEq` and `Eq`, `PartialOrd` and `Ord`, or `Default`, which call yours. A struct that shows its fields is copied for each `==`, and one that hides them isn't |
| `val largest<T: Ord> : &Vector<T> -> &T?`, or `val pair<A, B> : A -> B -> (A, B)` | `pub fn largest<T: Largest>(xs: &[T]) -> Option<T>`, or `pub fn pair<A: Pair<B>, B>(a: A, b: B) -> (A, B)`. The trait comes with it, and has code for each matching type combination |
| `val LIMIT : u32`, a constant | `pub const LIMIT: u32`, with text as a `&str` and a Vector as a `&[T]`. One that Rust can't have as a constant, such as a Map, is a function: `ages()` for `AGES` |
| `type Id = distinct u32` | `pub struct Id(pub u32)` |
| A type from a Rust crate, such as `Rust.orders.Order` | That type, `orders::Order` |

A result is always a value of its own. If a function gives back a borrow, Rust gets a copy.

Text and lists of numbers go in without a copy, and so do lists of types from Rust crates.
A `String` or a `Vec` of these that is given away, or that comes back, isn't copied either.
Your own structs are copied, one by one, and so is a list of them or of texts, in each call.
For a long list, one call for all of it is better than a call for each item. A Map or a Set
is copied each time too, and as Rust's own type it has no order: if the order matters, give
Rust a `Vector<(K, V)>`, which `to_vector` makes.

### Errors That Stop

What stops a program in Nozomi, such as a place outside a list, is a panic in Rust. It has
the message and the line in the `.nz`, and `catch_unwind` can catch it.

- What a function was changing through a `&mut` keeps the changes up to there.
- If it happens on a thread of a `par for`, the others finish their work, and then the panic
  goes on in the thread that called.
- If it happens while tasks run, in a `par for` with an `await`, it can't be caught: the
  process ends with the message.
- If you write `unsafe` yourself, it has to be right when an error leaves the function halfway.

### What a Crate Can't Have

Not yet: hidden generic types, generic methods, your own traits, `async` functions, and
functions that are kept or given back. Nor SIMD types, which Rust has only in its nightly
version. `nozomi build` says where one is, and what to do instead. A function can use all of
them inside.

The crate works on computers with 64 bits. With 32 it doesn't build, and the error says why: in
Nozomi a `usize` has 64 bits everywhere, and a program may count on that.

A function that calls itself very often needs a thread with a large stack: a program in Nozomi
has one, and here it is the thread that calls. The crate uses the memory allocator of the
program that it is in, and two crates from Nozomi know nothing of each other: an `Item` of one
isn't an `Item` of the other, unless both take it from the same Rust crate.

## What Is Missing

- Macros.
- Your own crates under a `.cargo/config.toml` that sets `[build] target`.
- Async functions, so async crates such as `tokio` don't work.
- Some associated types of Rust's own traits. `J::Item` and `J::IntoIter` work
  if all that a function wants of `J` is that a `for` can go over it. Give it a
  Vector: a Map or a Range needs `.to_vector` or `.collect` first.
- Functions that need a type with another default than the usual one, such as an
  `IndexMap` with its own hasher.
- Functions that take borrows of texts or lists inside a list, as in `&[&[String]]`.
- A value whose type has no name, such as one with a closure or a `ParseIntError` in
  its brackets, can be used only where it is made. It can't be shown, stored or
  given to a function of yours, and what is in it can't be taken out.
- `check` doesn't know everything that a Rust function wants of its arguments. It finds
  a value of Nozomi's own type that lacks a trait of the crate, or one of `Copy`,
  `Display`, `ToString`, `Eq`, `Ord`, `Hash`, `Iterator`, `IntoIterator` and `Fn`. This
  also goes for what a method wants of its type, such as the `Ord` keys of a `BTreeMap`,
  and of the items in a list, such as `Ord` in `par_sort`. It knows what the types of a
  crate can be made from, as with `Into<Text>`, what has bytes, that only numbers add up,
  and that a key is looked up by its own type.
  The rest is found by `run` and `build`:
  - other traits of Rust's library, such as `Debug`, and most with a type in their
    brackets, such as `Extend<T>`;
  - values of a type from a crate, or of one with a Rust derive;
  - a function of yours without types in its signature that passes its argument on;
  - text where only one of `&str` and `String` will do;
  - traits of a crate that hides an `impl` with `#[doc(hidden)]`.

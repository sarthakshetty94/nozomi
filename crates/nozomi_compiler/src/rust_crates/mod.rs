//! Rust crates, for `use Rust.regex.Regex`.
//!
//! `package.toml` lists the crates. `cargo.rs` builds them and asks `rustdoc`
//! what is in them, `docs.rs` reads its answer, and `import.rs` turns what the
//! program uses into Nozomi declarations without bodies. The checker treats
//! those like any others. `lower/rust_calls.rs` and `rust/convert.rs` make
//! calls to them real calls of the crate.

mod cargo;
mod docs;
mod import;

pub use cargo::{cache, dependencies, find_manifest, line_for, name_in, new_lock, version_in, CratesFor, Newer};
pub use import::{written_type, Found, Importer, Problem, RustModule};

use crate::ast::{Expr, ExprKind, FnDef};
use crate::core::Ty;
use crate::lower::INTS;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

/// Before the name of a trait that a function of a crate asks for. A program that asks
/// for one itself writes only the name.
pub const ASKED: &str = "asked ";

/// The crates a program uses, and what the backend needs to call them.
#[derive(Debug, Clone, Default)]
pub struct Crates {
    /// Functions and methods, by `Rust.regex.Regex.new`. A conversion like
    /// `From` has one for each type it takes.
    pub fns: HashMap<String, Vec<RustFn>>,
    /// Structs and enums, by `Rust.regex.Regex`.
    pub types: HashMap<String, RustType>,
    /// The types of the program with a Rust derive.
    pub derives: HashMap<String, Derives>,
    /// The library Set may be called Nozomi.Set if the program has a Set too.
    pub set: Option<String>,
    /// A crate for Rust has a type for `Error`.
    pub shows_error: bool,
    pub libraries: Libraries,
    /// The associated types of traits, by the name of a `RustTy::Assoc`, and what
    /// each impl says they are.
    pub families: HashMap<String, Vec<RustFamily>>,
}

/// See `Family` in the syntax tree.
#[derive(Debug, Clone)]
pub struct RustFamily {
    pub params: Vec<String>,
    pub args: Vec<RustTy>,
    pub is: RustTy,
}

/// `deriving Rust.serde.Serialize`
#[derive(Debug, Clone)]
pub struct Derives {
    /// `::serde::Serialize`. A type that only a crate for Rust shows has none.
    pub paths: Vec<String>,
    pub attributes: HashMap<String, Vec<(String, crate::ast::Span)>>,
    /// The type that has them.
    pub span: crate::ast::Span,
    /// A crate for Rust shows it without its fields.
    pub is_hidden: bool,
}

impl Crates {
    /// Does a crate for Rust show this type without its fields?
    pub fn is_hidden(&self, t: &Ty) -> bool {
        matches!(t, Ty::Named(n, _) if self.derives.get(n).is_some_and(|d| d.is_hidden))
    }
    /// Does the program use any Rust? Then only `rustc` can run it.
    pub fn is_used(&self) -> bool {
        !self.fns.is_empty() || !self.types.is_empty()
    }
    /// The type with what its associated types are, where that is known.
    pub fn settled(&self, t: &RustTy) -> RustTy {
        let t = t.map(&mut |t| self.settled(t));
        let RustTy::Assoc(name, args) = &t else { return t };

        for family in self.families.get(name).into_iter().flatten() {
            let pattern = RustTy::Tuple(family.args.clone());

            if let Some(known) = pattern.filled_as(&RustTy::Tuple(args.clone())) {
                return self.settled(&family.is.with(&known));
            }
        }

        t
    }
    /// How a type of the program is spelled inside a Rust type: the `String`
    /// of an `IndexMap<String, u32>` is Rust's.
    pub fn inside(&self, t: &Ty) -> RustTy {
        let one = |t: &Ty| self.inside(t).boxed();

        if let Some((name, args)) = exact_name(t) {
            return match (name, args) {
                (SLICE, [t]) => RustTy::Slice(one(t)),
                (ARRAY, [t, Ty::Named(len, _)]) => RustTy::Array(one(t), len.clone()),
                (VEC, [t]) => RustTy::Vec(one(t)),
                (BOX, [t]) => RustTy::Box(one(t)),
                (RANGE, [t]) => RustTy::Range(one(t)),
                (UNNAMED, _) => RustTy::Assoc(UNNAMED.into(), vec![]),
                _ => RustTy::Text(TEXTS.iter().find(|t| t.1 == name).map_or(Text::String, |t| t.0)),
            };
        }

        match t {
            Ty::Unit => RustTy::Unit,
            Ty::Bool => RustTy::Prim("bool".into()),
            Ty::Char => RustTy::Prim("char".into()),
            Ty::Int(n) | Ty::Float(n) => RustTy::Prim(n.to_string()),
            Ty::Str => RustTy::Text(Text::String),
            Ty::Vector(t) => RustTy::Vec(one(t)),
            Ty::Option(t) => RustTy::Option(one(t)),
            Ty::Result(a, b) => RustTy::Result(one(a), one(b)),
            Ty::Map(a, b) => RustTy::Map(one(a), one(b)),
            Ty::Named(n, args) if self.set.as_ref() == Some(n) && args.len() == 1 => {
                RustTy::Set(n.clone(), one(&args[0]))
            }
            Ty::Tuple(ts) => RustTy::Tuple(ts.iter().map(|t| self.inside(t)).collect()),
            // Rust has its own words for these two.
            Ty::Ref(t) if **t == Ty::Str => RustTy::Ref(false, RustTy::Text(Text::Str).boxed()),
            Ty::Ref(t) if matches!(**t, Ty::Vector(_)) => {
                RustTy::Ref(false, RustTy::Slice(one(vector_item(t))).boxed())
            }
            Ty::Ref(t) => RustTy::Ref(false, one(t)),
            Ty::RefMut(t) => RustTy::Ref(true, one(t)),
            Ty::Named(n, _) if is_number(n) => RustTy::Number(n.clone()),
            Ty::Named(n, args) if n.starts_with("Rust.") => {
                RustTy::Named(n.clone(), args.iter().map(|t| self.inside(t)).collect())
            }
            Ty::Named(n, _) if self.derives.contains_key(n) => RustTy::Twin(t.clone()),
            Ty::Error if self.shows_error => RustTy::Twin(Ty::Error),
            t => RustTy::Core(t.clone()),
        }
    }
}

/// What `rustc` needs to find the built crates.
#[derive(Debug, Clone, Default)]
pub struct Libraries {
    /// `regex` and its `.rlib`.
    pub crates: Vec<(String, PathBuf)>,
    /// Folders with the crates those use.
    pub folders: Vec<PathBuf>,
    /// Folders and names of libraries in other languages.
    pub native: Vec<String>,
    /// What Cargo tells a program about its own package, as `CARGO_PKG_VERSION`.
    /// `#[command(version)]` of `clap` reads it.
    pub package: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct RustFn {
    /// How Rust calls it.
    pub path: Path,
    pub params: Vec<RustTy>,
    pub ret: RustTy,
    /// Its own type parameters.
    pub generics: Vec<Generic>,
    pub is_unsafe: bool,
    /// A constant: its name is all there is to call.
    pub is_value: bool,
    /// The arguments whose borrows the result holds. `true`: not the borrow
    /// itself, but those inside what it points to.
    pub lends: Vec<(usize, bool)>,
    /// The arguments that a `&mut` argument, the first number, can keep: `sink.put text`.
    pub keeps: Vec<(usize, usize, bool)>,
    /// The arguments that another thread may get, which have to be `Send`. `true`: that
    /// threads may share, which have to be `Sync`.
    pub to_threads: Vec<(usize, bool)>,
}

#[derive(Debug, Clone)]
pub enum Path {
    Free(String),
    /// A method: the type, the trait it comes from, and its name.
    Method(RustTy, Option<(String, Vec<RustTy>)>, String),
    /// A variant of this enum. It is only called when it holds something.
    Variant(RustTy, String),
    /// A struct made from these fields, or a variant of an enum.
    Record(RustTy, Option<String>, Vec<String>),
    /// A copy of the first argument with these fields changed.
    Update(Vec<String>),
    /// `*place = value`
    Set,
}

/// A type parameter of a function, and how text is passed for it.
#[derive(Debug, Clone)]
pub struct Generic {
    pub name: String,
    pub text: TextAs,
    /// It has no bounds, so a value of the program fits as it is.
    pub is_free: bool,
    /// The function it can be, if it can: `FnMut(&Captures) -> String`.
    pub function: Option<RustTy>,
    /// Its trait is there for a `[T; 2]` and not for a `Vec<T>`.
    pub is_array: bool,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum TextAs {
    /// `&str`
    Borrowed,
    /// `String`
    Owned,
    /// `str`, for a parameter that Rust itself takes as `&T`.
    Unsized,
}

/// What Rust says about `Send` or `Sync` of a type.
#[derive(Debug, Clone, Default)]
pub struct OnThreads {
    pub never: bool,
    /// Which of its type parameters have to be `Send`, and `Sync`, so that it is.
    pub send_if: Vec<bool>,
    pub sync_if: Vec<bool>,
}

#[derive(Debug, Clone)]
pub struct RustType {
    /// `::regex::Regex`
    pub path: String,
    /// `dyn ::shapes::Shape`, if it is a box with that. The types in its brackets
    /// are `{0}` and so on, here and in the path.
    pub object: Option<String>,
    /// Which of its type parameters are numbers.
    pub numbers: Vec<bool>,
    /// How many lifetimes it takes: it borrows from something if it has any.
    pub lifetimes: usize,
    pub is_struct: bool,
    pub clone: bool,
    /// Which of its type parameters have to be `Copy`, and `Clone`, so that it is.
    pub copy_if: Vec<bool>,
    pub clone_if: Vec<bool>,
    /// Can it go to another thread (`Send`), and can threads share it (`Sync`)?
    pub send: OnThreads,
    pub sync: OnThreads,
    pub display: bool,
    pub debug: bool,
    /// Its fields, or those of each variant, by `field` or `Variant.0`.
    pub fields: HashMap<String, RustTy>,
    /// The structs and variants with a field the program can't see: `""` for
    /// the struct itself.
    pub partial: HashSet<String>,
}

/// A type in the signature of a Rust function.
#[derive(Debug, Clone, PartialEq)]
pub enum RustTy {
    Unit,
    /// A number, a `bool` or a `char`.
    Prim(String),
    Text(Text),
    Vec(Box<RustTy>),
    Slice(Box<RustTy>),
    Array(Box<RustTy>, String),
    /// `HashMap`, which is a `Map` in Nozomi.
    Map(Box<RustTy>, Box<RustTy>),
    Set(String, Box<RustTy>),
    /// `impl IntoIterator<Item = T>` and `impl Iterator<Item = T>`
    Iter(Box<RustTy>),
    Option(Box<RustTy>),
    Result(Box<RustTy>, Box<RustTy>),
    Tuple(Vec<RustTy>),
    Box(Box<RustTy>),
    Ref(bool, Box<RustTy>),
    Range(Box<RustTy>),
    /// A parameter that takes a range with or without its end.
    AnyRange(Box<RustTy>),
    /// `true`: it may change what is around it, as an `FnMut` that isn't kept can.
    Fn(Vec<RustTy>, Box<RustTy>, bool),
    /// An error that is only a message in Nozomi: `Box<dyn Error>`.
    Error,
    /// A type of a crate, `Rust.regex.Match`, or one of the program.
    Named(String, Vec<RustTy>),
    /// `impl Trait` in a result, as the type of a box with it.
    Impl(Box<RustTy>),
    /// The `3` of a `Matrix<f64, 3>`.
    Number(String),
    Param(String),
    /// `<T as Shape>::Side`: the name of the associated type, and what it is for.
    Assoc(String, Vec<RustTy>),
    /// A type of the program that has no Rust spelling here.
    Core(Ty),
    /// A type of the program with a Rust derive. Rust gets a twin of it, with a
    /// `String` and a `Vec` where the type itself has Nozomi's own.
    Twin(Ty),
}

/// The kinds of text Rust has. Nozomi has one: `String`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Text {
    Str,
    String,
    Cow,
    Path,
    PathBuf,
    OsStr,
    OsString,
}

/// Rust's operator traits and the operators as `Rust.*.0` names them: the
/// first impl of `*` is the function `Rust.*.0`, the next one `Rust.*.1`.
const OPERATORS: &[(&str, &str)] = &[
    ("Add", "+"),
    ("Sub", "-"),
    ("Mul", "*"),
    ("Div", "/"),
    ("Rem", "%"),
    ("Shl", "<<"),
    ("Shr", ">>"),
    ("BitXor", "^"),
    ("BitAnd", "&&"),
    ("BitOr", "||"),
    ("AddAssign", "+="),
    ("SubAssign", "-="),
    ("MulAssign", "*="),
    ("DivAssign", "/="),
    ("RemAssign", "%="),
    ("Neg", NEG),
    ("Not", NOT),
    ("Index", INDEX),
    ("IndexMut", INDEX_MUT),
];
pub const NEG: &str = "-x";
pub const NOT: &str = "!x";
pub const INDEX: &str = "[]";
pub const INDEX_MUT: &str = "[]=";

/// What Nozomi has only a near type for, in the brackets of a Rust type. A `Found<Cow<str>>`
/// is no `Found<String>`, so there it is the type `Rust.(Cow<str>)`.
const SLICE: &str = "[_]";
const ARRAY: &str = "[_; _]";
const VEC: &str = "Vec";
const BOX: &str = "Box";
const RANGE: &str = "std::ops::Range";
/// What nobody can write a type for: a closure, an iterator, an error of any kind.
const UNNAMED: &str = "_";
const TEXTS: &[(Text, &str)] = &[
    (Text::Str, "str"),
    (Text::String, "std::string::String"),
    (Text::Cow, "Cow<str>"),
    (Text::Path, "Path"),
    (Text::PathBuf, "PathBuf"),
    (Text::OsStr, "OsStr"),
    (Text::OsString, "OsString"),
];

fn exact(name: &str, args: Vec<Ty>) -> Ty {
    Ty::Named(format!("Rust.({name})"), args)
}
/// The `Cow<str>` of `Rust.(Cow<str>)`, and what is in its own brackets.
fn exact_name(t: &Ty) -> Option<(&str, &[Ty])> {
    let Ty::Named(name, args) = t else { return None };
    Some((name.strip_prefix("Rust.(")?.strip_suffix(')')?, args))
}
/// Nozomi's own type for such a one: `String` for `Rust.(Cow<str>)`.
pub fn near(t: &Ty) -> Option<Ty> {
    let (name, args) = exact_name(t)?;
    let first = || Box::new(args[0].clone());
    Some(match name {
        SLICE | ARRAY | VEC => Ty::Vector(first()),
        BOX => *first(),
        RANGE => Ty::Range(first()),
        UNNAMED => Ty::Unit,
        _ => Ty::Str,
    })
}
/// The `u8` of a `[u8; 4]`, which can be copied if that can.
pub fn copied_items(t: &Ty) -> Option<&Ty> {
    exact_name(t).filter(|t| t.0 == ARRAY).map(|t| &t.1[0])
}
/// How a message shows it: `[u8; 4]`.
pub fn shown_exactly(t: &Ty) -> Option<String> {
    let (name, args) = exact_name(t)?;
    let mut args = args.iter().map(|t| t.to_string());
    Some(match name {
        SLICE | ARRAY => args.fold(name.to_string(), |text, t| text.replacen('_', &t, 1)),
        VEC | BOX | RANGE => format!("{name}<{}>", args.next().unwrap_or_default()),
        _ => name.to_string(),
    })
}
fn has(t: &Ty, test: &impl Fn(&str) -> bool) -> bool {
    match t {
        Ty::Vector(t) | Ty::Option(t) | Ty::Ref(t) | Ty::RefMut(t) | Ty::Stored(t) => has(t, test),
        Ty::Map(a, b) | Ty::Result(a, b) => has(a, test) || has(b, test),
        Ty::Tuple(ts) => ts.iter().any(|t| has(t, test)),
        Ty::Named(_, ts) => exact_name(t).is_some_and(|t| test(t.0)) || ts.iter().any(|t| has(t, test)),
        _ => false,
    }
}
/// Is there a type like `Rust.(Cow<str>)` in this one, which a program can't write?
pub fn has_exact(t: &Ty) -> bool {
    has(t, &|_| true)
}
/// Is there something without a name in the brackets of a Rust type here?
pub fn has_unnamed(t: &Ty) -> bool {
    has(t, &|name| name == UNNAMED)
}
fn vector_item(t: &Ty) -> &Ty {
    let Ty::Vector(t) = t else { unreachable!("it is a Vector") };
    t
}

/// A name that Rust has another use for is written `r#ref`.
pub fn rust_word(name: &str) -> String {
    const WORDS: &[&str] = &[
        "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "do", "dyn", "else", "enum",
        "extern", "false", "final", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "macro", "match", "mod",
        "move", "mut", "override", "priv", "pub", "ref", "return", "static", "struct", "trait", "true", "try", "type",
        "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
    ];

    if WORDS.contains(&name) {
        format!("r#{name}")
    } else {
        name.to_string()
    }
}
/// `::r#gen::Counter` for `gen::Counter`.
fn rust_path(path: &str) -> String {
    path.split("::").map(|name| format!("::{}", rust_word(name))).collect()
}

/// The `*` of `Rust.*.0`.
pub fn operator_key(name: &str) -> Option<&'static str> {
    let key = name.strip_prefix("Rust.")?.rsplit_once('.')?.0;
    OPERATORS.iter().map(|o| o.1).find(|k| *k == key)
}

/// The method `shuffle` of a trait, for a type that Nozomi has itself, is the
/// function `Rust.(shuffle).0`.
pub fn trait_method(name: &str) -> Option<&str> {
    name.strip_prefix("Rust.(")?.rsplit_once(").").map(|n| n.0)
}
/// Is this the name of an associated type: `Rust.<shapes.Shape>.Side`?
pub fn is_family(name: &str) -> bool {
    name.starts_with("Rust.<")
}

/// A method can be there once for each kind of its type: the `new` of a
/// `Matrix<f64, 2>`, and that of a `Matrix<f64, 3>`, which is `new#1`.
pub fn numbered(name: &str, version: usize) -> String {
    if version == 0 {
        name.into()
    } else {
        format!("{name}#{version}")
    }
}
pub fn is_version_of(version: &str, name: &str) -> bool {
    version.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('#'))
}
/// What a `for` over a Rust collection gives, as if it were a method: from the
/// collection itself, and from a borrow of it.
pub const ITEM: &str = "(item)";
pub const LENT_ITEM: &str = "(lent item)";

/// `Rust.shapes.dyn Shape` is the type of a `Box<dyn Shape>`.
const OBJECT: &str = ".dyn ";
/// Without the box, as in `&dyn Shape`, there is this after it.
const UNBOXED: &str = " + ?Sized";

/// `Rust.shapes.dyn Shape` in a message is `dyn Rust.shapes.Shape`.
pub fn with_dyn_first(text: &str) -> String {
    let mut out = text.to_string();

    while let Some(at) = out.find(OBJECT) {
        let start = out[..at].rfind(|c: char| !c.is_alphanumeric() && c != '_' && c != '.').map_or(0, |i| i + 1);
        out.replace_range(at..at + OBJECT.len(), ".");
        out.insert_str(start, "dyn ");
        out = out.replace(" + '_", "").replace(UNBOXED, "");
    }

    out
}

/// Is this name of a type a number, as the `3` in `Matrix<f64, 3>`?
pub fn is_number(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_digit())
}

/// Is it the name of a number, and not something to work out: `N + 1`?
fn is_name(text: &str) -> bool {
    text.starts_with(char::is_alphabetic)
        && text.chars().all(|c| c.is_alphanumeric() || c == '_')
        && text != "true"
        && text != "false"
}

impl Ty {
    /// A type that only `rustc` knows.
    pub fn hidden() -> Ty {
        Ty::Named("Rust._".into(), vec![])
    }
}

/// The body of every imported function starts here, past the end of any file.
const FOREIGN: usize = usize::MAX;

/// Is this the declaration of a Rust function?
pub fn is_foreign(def: &FnDef) -> bool {
    def.body.span.start == FOREIGN
}
fn no_body() -> Expr {
    Expr { kind: ExprKind::Todo, span: FOREIGN..FOREIGN }
}

impl RustTy {
    pub fn boxed(self) -> Box<RustTy> {
        Box::new(self)
    }
    /// This type in the brackets of another one: `&str` in `Found<&str>`. `inside` gives
    /// back the same type.
    pub fn exactly(&self) -> Ty {
        let one = |t: &RustTy| Box::new(t.exactly());

        match self {
            _ if self.is_unnamed() => exact(UNNAMED, vec![]),
            RustTy::Unit | RustTy::Param(_) | RustTy::Assoc(..) => Ty::Unit,
            RustTy::Prim(p) => match p.as_str() {
                "bool" => Ty::Bool,
                "char" => Ty::Char,
                "f32" => Ty::Float("f32"),
                "f64" => Ty::Float("f64"),
                p => INTS.iter().find(|i| **i == p).map_or(Ty::Unit, |i| Ty::Int(i)),
            },
            RustTy::Ref(mutable, t) => {
                let to = match &**t {
                    RustTy::Text(Text::Str) if !mutable => Ty::Str,
                    RustTy::Text(Text::String) if !mutable => exact(TEXTS[1].1, vec![]),
                    RustTy::Slice(t) if !mutable => Ty::Vector(one(t)),
                    RustTy::Vec(t) if !mutable => exact(VEC, vec![t.exactly()]),
                    t => t.exactly(),
                };

                if *mutable {
                    Ty::RefMut(Box::new(to))
                } else {
                    to.by_ref()
                }
            }
            RustTy::Text(Text::String) => Ty::Str,
            RustTy::Text(text) => exact(TEXTS.iter().find(|t| t.0 == *text).map_or("", |t| t.1), vec![]),
            RustTy::Vec(t) => Ty::Vector(one(t)),
            RustTy::Slice(t) => exact(SLICE, vec![t.exactly()]),
            RustTy::Array(t, len) => exact(ARRAY, vec![t.exactly(), Ty::Named(len.clone(), vec![])]),
            RustTy::Box(t) => exact(BOX, vec![t.exactly()]),
            RustTy::Range(t) | RustTy::AnyRange(t) => exact(RANGE, vec![t.exactly()]),
            RustTy::Option(t) => Ty::Option(one(t)),
            RustTy::Result(a, b) => Ty::Result(one(a), one(b)),
            RustTy::Map(a, b) => Ty::Map(one(a), one(b)),
            RustTy::Set(n, t) => Ty::Named(n.clone(), vec![t.exactly()]),
            RustTy::Tuple(ts) => Ty::Tuple(ts.iter().map(RustTy::exactly).collect()),
            RustTy::Number(n) => Ty::Named(n.clone(), vec![]),
            RustTy::Named(n, args) => Ty::Named(n.clone(), args.iter().map(RustTy::exactly).collect()),
            RustTy::Core(t) | RustTy::Twin(t) => t.clone(),
            RustTy::Iter(_) | RustTy::Impl(_) | RustTy::Fn(..) | RustTy::Error => unreachable!("they have no name"),
        }
    }
    /// Is it a type that nobody can write, such as that of a closure?
    pub fn is_unnamed(&self) -> bool {
        matches!(self, RustTy::Iter(_) | RustTy::Impl(_) | RustTy::Fn(..) | RustTy::Error) || self.was_unnamed()
    }
    /// Was it one in the brackets of another type? Then this is all that is known of it.
    pub fn was_unnamed(&self) -> bool {
        matches!(self, RustTy::Assoc(n, _) if n == UNNAMED)
    }
    /// Do `f` to each type directly inside.
    pub fn map(&self, f: &mut impl FnMut(&RustTy) -> RustTy) -> RustTy {
        use RustTy::*;
        let mut one = |t: &RustTy| f(t).boxed();

        match self {
            Unit | Prim(_) | Text(_) | Error | Param(_) | Core(_) | Twin(_) | Number(_) => self.clone(),
            Set(n, t) => Set(n.clone(), one(t)),
            Vec(t) => Vec(one(t)),
            Slice(t) => Slice(one(t)),
            Array(t, n) => Array(one(t), n.clone()),
            Iter(t) => Iter(one(t)),
            Option(t) => Option(one(t)),
            Box(t) => Box(one(t)),
            Impl(t) => Impl(one(t)),
            Range(t) => Range(one(t)),
            AnyRange(t) => AnyRange(one(t)),
            Ref(m, t) => Ref(*m, one(t)),
            Result(a, b) => Result(one(a), one(b)),
            Map(a, b) => Map(one(a), one(b)),
            Tuple(ts) => Tuple(ts.iter().map(f).collect()),
            Named(n, ts) => Named(n.clone(), ts.iter().map(f).collect()),
            Assoc(n, ts) => Assoc(n.clone(), ts.iter().map(f).collect()),
            Fn(ps, r, changes) => {
                let r = one(r);
                Fn(ps.iter().map(f).collect(), r, *changes)
            }
        }
    }
    /// The types directly inside.
    pub fn parts(&self) -> Vec<&RustTy> {
        use RustTy::*;

        match self {
            Unit | Prim(_) | Text(_) | Error | Param(_) | Core(_) | Twin(_) | Number(_) => vec![],
            Vec(t)
            | Set(_, t)
            | Impl(t)
            | Slice(t)
            | Array(t, _)
            | Iter(t)
            | Option(t)
            | Box(t)
            | Range(t)
            | AnyRange(t)
            | Ref(_, t) => {
                vec![t]
            }
            Result(a, b) | Map(a, b) => vec![a, b],
            Tuple(ts) | Named(_, ts) | Assoc(_, ts) => ts.iter().collect(),
            Fn(ps, r, _) => ps.iter().chain([&**r]).collect(),
        }
    }
    pub fn any(&self, test: &impl Fn(&RustTy) -> bool) -> bool {
        test(self) || self.parts().into_iter().any(|t| t.any(test))
    }
    pub fn mentions(&self, param: &str) -> bool {
        self.any(&|t| matches!(t, RustTy::Param(p) | RustTy::Array(_, p) if p == param))
    }
    /// Is each `other` one of these too: a `Matrix<f64, 2>` is a `Matrix<T, N>`.
    pub fn covers(&self, other: &RustTy) -> bool {
        self.fits(other, &mut HashMap::new())
    }
    /// The same, with what its parameters are then.
    pub fn filled_as(&self, other: &RustTy) -> Option<HashMap<String, RustTy>> {
        let mut known = HashMap::new();
        let fits = self.fits(other, &mut known);
        fits.then(|| known.into_iter().map(|(name, t)| (name.to_string(), t.clone())).collect())
    }
    /// How many type parameters it has.
    pub fn params(&self) -> usize {
        match self {
            RustTy::Param(_) => 1,
            RustTy::Array(t, n) => t.params() + usize::from(is_name(n)),
            // It follows from the others.
            RustTy::Assoc(..) => 0,
            t => t.parts().into_iter().map(|t| t.params()).sum(),
        }
    }
    /// Can `other` be made from this type by filling in its parameters, and with
    /// what?
    fn fits<'t>(&'t self, other: &'t RustTy, known: &mut HashMap<&'t str, &'t RustTy>) -> bool {
        match self {
            RustTy::Param(p) => return *known.entry(p).or_insert(other) == other,
            // It follows from the others.
            RustTy::Assoc(..) => return true,
            _ => {}
        }

        let (xs, ys) = (self.parts(), other.parts());
        // Without what is inside, they have to be the same.
        let shell = |t: &RustTy| t.map(&mut |_| RustTy::Unit);

        let same = match (self, other) {
            (RustTy::Array(_, n), RustTy::Array(_, m)) => n == m || is_name(n),
            (RustTy::Text(_), RustTy::Text(_)) => true,
            _ => shell(self) == shell(other),
        };

        same && xs.len() == ys.len() && xs.into_iter().zip(ys).all(|(x, y)| x.fits(y, known))
    }
    /// Is it a `dyn Shape` that isn't in a box?
    pub fn is_unboxed(&self) -> bool {
        matches!(self, RustTy::Named(n, _) if n.ends_with(UNBOXED))
    }
    /// Is it a box with a trait's value in it: `Box<dyn Shape>`?
    pub fn is_object(&self) -> bool {
        matches!(self, RustTy::Named(n, _) if n.contains(OBJECT))
    }
    /// Text, a list or anything else that has to be put back after a call that
    /// changes it.
    pub fn is_swapped(&self) -> bool {
        matches!(self, RustTy::Ref(true, t) if matches!(**t, RustTy::Text(Text::String) | RustTy::Vec(_) | RustTy::Twin(_)))
    }
    /// Is a value of this type the same in Rust and in Nozomi?
    pub fn is_same(&self) -> bool {
        use RustTy::*;

        match self {
            Unit | Prim(_) | Named(..) | Core(_) => true,
            Option(_) | Result(..) | Tuple(_) | Ref(..) => self.parts().into_iter().all(|t| t.is_same()),
            _ => false,
        }
    }
    /// Does it hold a borrow? Then Nozomi lends a value for it. One in the brackets of a
    /// Rust type is a part of the value, which is the same in both.
    pub fn holds_borrow(&self) -> bool {
        !matches!(self, RustTy::Fn(..) | RustTy::Named(..))
            && (matches!(self, RustTy::Ref(..)) || self.parts().into_iter().any(|t| t.holds_borrow()))
    }
    /// Does Rust get a borrow of a copy of a `from`, as for a `&[String]`? The strings of a
    /// Vector are Nozomi's own.
    pub fn is_lent_as_copy(&self, from: Option<&Ty>) -> bool {
        let is_plain = |t: &RustTy| t.is_same() && !t.holds_borrow();

        match self {
            RustTy::Ref(true, _) => self.is_swapped(),
            RustTy::Ref(false, t) => match &**t {
                RustTy::Text(Text::Str | Text::Path | Text::OsStr) | RustTy::Fn(..) => false,
                RustTy::Slice(t) => !is_plain(t) && !t.is_item_of(from),
                t => !t.is_unboxed() && !is_plain(t),
            },
            _ => false,
        }
    }
    /// Are the items of this Vector already such borrows: a `Vector<&Rule>` for a `&[&Rule]`?
    pub fn is_item_of(&self, list: Option<&Ty>) -> bool {
        matches!((self, list), (RustTy::Ref(false, _), Some(Ty::Vector(t))) if self.is_same() && self.exactly() == **t)
    }
    /// Would each item be a borrow of such a copy, as for a `&[&[String]]`? Nothing keeps
    /// those for the call.
    pub fn lends_copies(&self) -> bool {
        let inside = |t: &RustTy| t.parts().into_iter().any(|t| t.is_lent_as_copy(None) || t.lends_copies());

        match self {
            RustTy::Fn(..) | RustTy::Named(..) => false,
            RustTy::Ref(_, t) if !matches!(**t, RustTy::Slice(_)) => t.lends_copies(),
            RustTy::Option(t) => t.lends_copies(),
            t => t.holds_borrow() && inside(t),
        }
    }
    /// What `&T` gives access to: `Option<&T>` for `&Option<T>`.
    pub fn behind(mutable: bool, t: &RustTy) -> RustTy {
        use RustTy::*;
        let behind = |t: &RustTy| RustTy::behind(mutable, t).boxed();

        match t {
            Option(t) => Option(behind(t)),
            Result(a, b) => Result(behind(a), behind(b)),
            Tuple(ts) => Tuple(ts.iter().map(|t| RustTy::behind(mutable, t)).collect()),
            Ref(m, t) => RustTy::behind(mutable && *m, t),
            Unit => Unit,
            t => Ref(mutable, t.clone().boxed()),
        }
    }
    pub fn with(&self, types: &HashMap<String, RustTy>) -> RustTy {
        match self {
            RustTy::Param(p) => types.get(p).cloned().unwrap_or_else(|| self.clone()),
            // `[T; N]`
            RustTy::Array(t, len) => {
                let len = if let Some(RustTy::Number(n) | RustTy::Param(n)) = types.get(len) { n } else { len };
                RustTy::Array(t.with(types).boxed(), len.clone())
            }
            t => t.map(&mut |t| t.with(types)),
        }
    }
}

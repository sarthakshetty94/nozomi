//! The typed core as Rust source.
//!
//! The output is one text: the program, then `runtime.rs` as the module
//! `nz`. `parts.rs` makes several files of a big one. Each piece of output remembers the Nozomi code it came from, so an
//! ownership error `rustc` finds is reported on the Nozomi line
//! (`translate_error`).

use crate::ast::{BinOp, Span};
use crate::core::*;
use crate::dyn_traits::is_dyn;
use crate::lower::{parse_spec, source_name};
use crate::rust_crates::{rust_word, RustTy};
use crate::usage;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::ops::Range;

macro_rules! put { ($w:expr, $($t:tt)*) => { write!($w.out, $($t)*).unwrap() } }

mod convert;
mod early;
mod library;
mod lifetimes;
mod order;
mod parts;
mod rooms;
mod threads;

use crate::ownership::graph::{indexed, is_early, is_late};
pub use library::{print_crate, Export};
use lifetimes::Lifetimes;

const RUNTIME: &str = include_str!("runtime.rs");
/// The rest of it for a program, and for a crate that Rust code uses.
const PROGRAM: &str = include_str!("runtime/program.rs");
const LIBRARY: &str = include_str!("runtime/library.rs");
const ARGUMENTS: &str = include_str!("runtime/arguments.rs");
const DECIMALS: &str = include_str!("runtime/decimals.rs");
const LANES: &str = concat!(include_str!("runtime/lanes.rs"), include_str!("runtime/registers.rs"));
const TEXT_LANES: &str = include_str!("runtime/text_lanes.rs");
const THREADS: &str = include_str!("runtime/threads.rs");
const NET: &str = include_str!("runtime/net.rs");
const RUNNING: &str = include_str!("runtime/running.rs");
const TOOLS: &str = include_str!("runtime/tools.rs");
const SYSTEM: &str = include_str!("runtime/system.rs");
const TASKS: &str = include_str!("runtime/tasks.rs");
const LOCKS: &str = include_str!("runtime/locks.rs");
const SMALL_BLOCKS: &str = include_str!("runtime/small_blocks.rs");
const SORT_GROUPS: &str = include_str!("runtime/sort_groups.rs");
const CALLS: &str = include_str!("runtime/calls.rs");
const UTF8: &str = include_str!("runtime/utf8.rs");
const TUPLES: &str = include_str!("runtime/tuples.rs");
/// Not for debug builds, whose tools must see every block.
const MEMORY: &str =
    "#[cfg(not(debug_assertions))]\n#[global_allocator]\nstatic MEMORY: nz::SmallBlocks = nz::SmallBlocks;\n\n";

pub struct Output {
    /// The text of all its files, one after another.
    pub source: String,
    /// Their names, and where each starts.
    pub files: Vec<(&'static str, usize)>,
    /// What is in the modules of a big program. Each is a file of its own: see `files()`.
    parts: Vec<parts::Part>,
    /// Ranges of `source` and the Nozomi code they came from, inner first.
    map: Vec<(Span, Span)>,
    /// The same for whole statements. Errors name something smaller.
    statements: Vec<(Span, Span)>,
    uses_crates: bool,
    /// Where it borrows text or a list from Rust, in `source` and in Nozomi.
    pub lent: Vec<(Span, Span)>,
    /// The attributes for Rust derives, in Nozomi.
    pub attributes: Vec<Span>,
}

static NO_CLOSURES: Closures = Closures { kept: BTreeSet::new(), returned: BTreeMap::new(), lending: Vec::new() };

/// How a matched value is held while it is taken apart.
#[derive(Clone, Copy, PartialEq)]
enum Held {
    Own,
    Ref,
    Mut,
}

struct Printer<'a> {
    out: String,
    map: Vec<(Span, Span)>,
    statements: Vec<(Span, Span)>,
    program: &'a Program,
    sources: &'a crate::link::Sources,
    /// Rust names of the program's types.
    names: HashMap<Ty, String>,
    types: HashMap<Ty, &'a TypeDef>,
    crates: &'a crate::rust_crates::Crates,
    filled_maps: &'a HashMap<Ty, String>,
    counter: usize,
    copied: &'a HashSet<Span>,
    lent: Vec<(Span, Span)>,
    attributes: Vec<Span>,
    /// The labels of the loops around this code.
    loops: Vec<String>,
    /// The variables with a `nz::Room` in the loops around this code, and its name.
    rooms: Vec<(String, String)>,
    /// The label of the `Kind::Inline` that a `return` here leaves.
    inline: Option<String>,
    /// The values without a name that a variable borrows, and the variable that
    /// each gets, until it has its value.
    unmade: HashMap<*const Expr, String>,
    /// The same once it does.
    made: HashMap<*const Expr, String>,
    /// Is this inside of a list that Rust keeps in the program itself?
    is_constant: bool,
    /// The names that are a `&mut` here, and a variable in the program.
    behind: HashSet<String>,
    /// The Rust types that have an `impl` to show them.
    shown: HashSet<String>,
    /// The `async` functions that each one of them calls.
    async_calls: HashMap<&'a str, HashSet<String>>,
    /// The function that is being printed.
    current: &'a str,
    /// The closures of the current function, and its type parameters.
    closures: &'a Closures,
    generics: Vec<String>,
    /// The types with more than one lifetime, see `has_behind`, and whether they
    /// have the first one, see `has_here`.
    with_behind: HashMap<Ty, bool>,
    reversed: order::Reversed,
    /// The parameters that need a function for any thread.
    shared: HashSet<(String, usize)>,
    /// Where each call of the program's own functions is in `out`, its place in
    /// the program, and which function it calls. A method that a `dyn` value
    /// picked has no place of its own.
    calls: Vec<(usize, Option<Span>, &'a str)>,
    /// The call that is printed next.
    next_call: Option<(Span, &'a str)>,
    /// The same for what it calls in Rust crates.
    rust_calls: Vec<(Range<usize>, Span)>,
    written: HashMap<&'a str, &'a str>,
    /// Can a program see when any value is dropped?
    sees_drops: bool,
    /// See `stored_type`.
    stored_types: RefCell<Vec<(Ty, String, String)>>,
    stored_names: RefCell<Names>,
    has_parts: bool,
    /// See `Output::parts`.
    parts: Vec<parts::Part>,
    /// Where the made code is in its crate.
    root: &'static str,
    /// For a crate that Rust code uses: see `library::Export::Type`.
    shown_types: BTreeMap<String, bool>,
    /// The types with an `impl` in the `.nzi`, and the trait.
    shown_impls: HashSet<(String, &'static str)>,
}

/// The type of a struct's field.
fn field(t: &TypeDef, name: &str) -> Ty {
    let TypeKind::Struct(fields) = &t.kind else { unreachable!() };
    fields.iter().find(|f| f.name == name).expect("a field of `std/core`").ty.clone()
}

/// Text and lists that Rust lends stay where they are, except in the places
/// `copied`: `text.push_str m.as_str` needs a copy if `m` is a match in `text`.
pub fn print<'a>(p: &'a Program, sources: &'a crate::link::Sources, copied: &'a HashSet<Span>) -> Output {
    let mut w = Printer::new(p, sources, copied);
    w.out.push_str("// Made by `nozomi build`. Changes here are lost.\n#![allow(warnings)]\n");
    w.out.push('\n');
    w.has_parts = parts::has_parts(p.fns.len());
    let has_lanes = w.code();

    if p.main.is_empty() {
        w.tests(p);
    } else {
        w.main(p);
    }

    w.out.push_str(MEMORY);
    w.runtime(&[PROGRAM, SMALL_BLOCKS, CALLS], has_lanes);
    w.table_of_calls();
    w.output(vec![("main.rs", 0)])
}

/// Texts, each only once, and the number of each.
#[derive(Default)]
struct Numbered {
    all: Vec<String>,
    numbers: HashMap<String, usize>,
}

impl Numbered {
    fn number(&mut self, text: &str) -> usize {
        self.numbers.get(text).copied().unwrap_or_else(|| {
            self.numbers.insert(text.to_string(), self.all.len());
            self.all.push(text.to_string());
            self.all.len() - 1
        })
    }
}

/// What Rust code with SIMD types has in it.
const LANE_NAMES: [&str; 3] = ["nz::lanes_", "nz::Lanes", "nz::Flags"];

fn names_lanes(source: &str) -> bool {
    LANE_NAMES.iter().any(|n| source.contains(n))
}

/// The part of the runtime for SIMD types, with only the numbers that the
/// program has lanes of: all of them take `rustc` 0.1 s.
fn lanes_used(source: &str) -> String {
    let used = |all: &[&'static str]| {
        let of = all.iter().filter(|of| source.contains(&format!("<{of}, ")));
        of.copied().collect::<Vec<_>>().join(" ")
    };
    let signed = used(&["i8", "i16", "i32", "i64"]);
    let unsigned = used(&["u8", "u16", "u32", "u64"]);
    let floats = used(&["f32", "f64"]);
    format!(
        "{LANES}signed_lanes!({signed});
unsigned_lanes!({unsigned});
float_lanes!({floats});
ints_from!({signed} {unsigned}, ({signed} {unsigned}));
floats_from!({floats}, ({signed} {unsigned} {floats}));
"
    )
}

impl<'a> Printer<'a> {
    fn new(p: &'a Program, sources: &'a crate::link::Sources, copied: &'a HashSet<Span>) -> Printer<'a> {
        let mut w = Printer {
            out: String::new(),
            map: Vec::new(),
            statements: Vec::new(),
            program: p,
            sources,
            names: HashMap::new(),
            types: HashMap::new(),
            crates: &p.crates,
            filled_maps: &p.filled_maps,
            counter: 0,
            copied,
            lent: Vec::new(),
            attributes: Vec::new(),
            loops: Vec::new(),
            rooms: Vec::new(),
            inline: None,
            unmade: HashMap::new(),
            made: HashMap::new(),
            is_constant: false,
            behind: HashSet::new(),
            shown: HashSet::new(),
            async_calls: p.fns.iter().filter(|f| f.is_async).map(|f| (f.name.as_str(), HashSet::new())).collect(),
            current: "",
            closures: &NO_CLOSURES,
            generics: Vec::new(),
            with_behind: HashMap::new(),
            reversed: HashSet::new(),
            shared: threads::shared(p),
            sees_drops: false,
            calls: Vec::new(),
            next_call: None,
            rust_calls: Vec::new(),
            written: p.fns.iter().filter_map(|f| Some((f.name.as_str(), f.written.as_deref()?))).collect(),
            stored_types: RefCell::new(Vec::new()),
            stored_names: RefCell::new(Names::default()),
            has_parts: false,
            parts: Vec::new(),
            root: "crate",
            shown_types: BTreeMap::new(),
            shown_impls: HashSet::new(),
        };

        for f in p.fns.iter().filter(|f| f.is_async) {
            let mut calls = HashSet::new();
            called(&mut f.body.clone(), &mut calls);
            calls.retain(|name| w.async_calls.contains_key(name.as_str()));
            w.async_calls.insert(&f.name, calls);
        }

        let mut type_names = Names::default();

        for t in p.types.iter() {
            let Ty::Named(n, args) = &t.ty else { continue };

            if has_behind(p, &t.ty) {
                w.with_behind.insert(t.ty.clone(), has_here(p, &t.ty, &mut Vec::new()));
            }

            // The runtime knows these by name.
            let known = !generics(&t.ty).is_empty() || n == crate::link::CORE_STRING;
            let types = if args.is_empty() { String::new() } else { t.ty.to_string() };
            let name = match known {
                true => crate::link::short_name(n).to_string(),
                false => type_names.add(&format!("{}_", n.replace('.', "_")), &types),
            };
            w.names.insert(t.ty.clone(), name);
            w.types.insert(t.ty.clone(), t);
        }

        for d in p.dyns.iter().filter(|d| has_behind(p, &d.ty)) {
            w.with_behind.insert(d.ty.clone(), has_here(p, &d.ty, &mut Vec::new()));
        }

        w.find_reversed(p);
        w
    }
    /// The types and functions. Do they have SIMD types of their own?
    fn code(&mut self) -> bool {
        let p = self.program;

        for t in p.types.iter() {
            let mut params = Vec::new();
            t.ty.params(&mut params);
            if !params.is_empty() && self.is_shown(&t.ty) {
                continue;
            }
            self.type_def(t);
            self.twin(t);
        }

        for d in &p.dyns {
            self.dyn_type(d);
        }

        for t in &p.rust_types {
            self.show_rust(t);
        }

        let mut has_lanes = names_lanes(&self.out);
        let mut functions = Vec::new();

        for f in p.fns.iter() {
            let start = self.out.len();
            self.function(f);
            functions.push(start..self.out.len());

            // Searches in text have a smaller part of the runtime.
            has_lanes =
                has_lanes || names_lanes(&self.out[start..]) && self.sources.locate(&f.span).0 != "std/core/string.nz";
        }

        if self.has_parts {
            self.divide(&functions);
        }

        for (t, name, written) in self.stored_types.take() {
            let args: Vec<_> = ["'a".to_string()].into_iter().chain(generics(&t)).collect();
            put!(self, "type {name}{} = {written};\n", angled(&args));
        }

        has_lanes
    }
    /// The module `nz`, with the `parts` that not every one has.
    fn runtime(&mut self, parts: &[&str], has_lanes: bool) {
        self.out.push_str("mod nz {");
        let start = self.out.len();
        self.out.push('\n');

        let lanes = if has_lanes {
            lanes_used(&self.out)
        } else if names_lanes(&self.out) {
            TEXT_LANES.to_string()
        } else {
            String::new()
        };

        let has_threads = self.out.contains("nz::par_");
        let has_tasks = self.out.contains("nz::run(") || !self.async_calls.is_empty() || self.out.contains("nz::Fut<");
        self.out.push_str(RUNTIME);
        self.out.push_str(SORT_GROUPS);
        self.out.push_str(UTF8);
        put!(self, "pub mod arguments {{\n{ARGUMENTS}}}\nmod decimals {{\n{DECIMALS}}}\n");
        parts.iter().for_each(|part| self.out.push_str(part));

        if has_threads || self.out.contains("nz::cores(") {
            self.out.push_str(THREADS);
        }

        let has_running = self.out.contains("nz::running_");
        let has_net = has_running || self.out.contains("nz::net_");
        let has_tasks = has_tasks || self.out.contains("nz::waiters_");

        if has_tasks || has_net {
            self.out.push_str(TASKS);
        }

        if has_net {
            self.out.push_str(NET);
        }

        if has_running {
            self.out.push_str(RUNNING);
        }

        if self.out.contains("nz::Tuple") {
            self.out.push_str(TUPLES);
        }

        if self.out.contains("nz::lock_") {
            self.out.push_str(LOCKS);
        }

        if ["nz::fs_", "nz::env_", "nz::process_", "nz::running_"].iter().any(|n| self.out.contains(n)) {
            self.out.push_str(TOOLS);
            put!(self, "mod system {{\n{SYSTEM}}}\n");
        }

        self.out.push_str(&lanes);

        if self.has_parts {
            self.parts.push((None, start..self.out.len()));
        }

        self.out.push_str("}\n");
    }
    fn output(self, files: Vec<(&'static str, usize)>) -> Output {
        let uses_crates = self.program.crates.is_used();
        Output {
            source: self.out,
            files,
            parts: self.parts,
            map: self.map,
            statements: self.statements,
            uses_crates,
            lent: self.lent,
            attributes: self.attributes,
        }
    }
    /// A variable of the program has a `_` before its number, and this has none.
    fn fresh(&mut self, base: &str) -> String {
        self.counter += 1;
        format!("{}{}", base.trim_end_matches('_'), self.counter)
    }
    /// A call that a crash shows: one of the program's own functions, in its own code.
    fn called(&self, f: &str, span: &Span) -> Option<(Span, &'a str)> {
        let is_own = self.written.contains_key(self.current);
        self.written.get(f).filter(|_| is_own).map(|name| (span.clone(), *name))
    }
    /// What `runtime/calls.rs` needs, at the end of the program.
    fn table_of_calls(&mut self) {
        let place = self.place_in_files();
        let (mut names, mut files) = (Numbered::default(), Numbered::default());
        let (calls, rust_calls) = (std::mem::take(&mut self.calls), std::mem::take(&mut self.rust_calls));

        let mut own: Vec<[usize; 6]> = calls
            .iter()
            .map(|(at, span, name)| {
                let (line, column) = place(*at);
                let (file, own_line, own_column) = span.as_ref().map_or((0, 0, 0), |s| self.numbers(s, &mut files));
                [line, column, names.number(name), file, own_line, own_column]
            })
            .collect();
        own.sort();

        let mut from_rust: Vec<[usize; 7]> = rust_calls
            .iter()
            .map(|(at, span)| {
                let ((line, column), (last_line, last_column)) = (place(at.start), place(at.end));
                let (file, own_line, own_column) = self.numbers(span, &mut files);
                [line, column, last_line, last_column, file, own_line, own_column]
            })
            .collect();
        from_rust.sort();

        let (names, files) = (names.all, files.all);
        put!(self, "static NAMES: &[&str] = &{names:?};\nstatic FILES: &[&str] = &{files:?};\n");
        put!(self, "static CALLS: &[[u32; 6]] = &{own:?};\nstatic FROM_RUST: &[[u32; 7]] = &{from_rust:?};\n");
    }
    /// A place in the program: the number of its file, the line and the column.
    fn numbers(&self, span: &Span, files: &mut Numbered) -> (usize, usize, usize) {
        let place = self.sources.place(span);
        let mut parts = place.rsplitn(3, ':');
        let mut number = || parts.next().and_then(|n| n.parse().ok()).expect("`file:line:column`");
        let (column, line) = (number(), number());
        (files.number(parts.next().expect("a file")), line, column)
    }

    fn at(&self, span: &Span) -> String {
        format!("{:?}", self.sources.place(span))
    }

    // ------------------------------------------------------------- types

    fn ty(&self, t: &Ty) -> String {
        self.ty_with(t, Lifetimes::all("'_"))
    }
    fn ty_with(&self, t: &Ty, lifetimes: Lifetimes) -> String {
        let here = lifetimes.here;
        let ty = |t: &Ty| self.ty_with(t, lifetimes);
        let all = |ts: &[Ty]| ts.iter().map(ty).collect::<Vec<_>>().join(", ");
        let borrow = |lifetime: &str| if lifetime == "'_" { "&".to_string() } else { format!("&{lifetime} ") };

        match t {
            Ty::Unit => "()".into(),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Int(n) | Ty::Float(n) => n.to_string(),
            Ty::Lanes("bool", n) => format!("nz::Flags<{n}>"),
            Ty::Lanes(of, n) => format!("nz::Lanes<{of}, {n}>"),
            Ty::Str => "String".into(),
            Ty::Error => "nz::Error".into(),
            Ty::Vector(t) => match self.lasting_items(t) {
                Some(items) => format!("nz::Borrows<{}, {items}>", ty(t)),
                None => format!("Vector<{}>", ty(t)),
            },
            Ty::Param(p) => p.clone(),
            Ty::Map(k, v) => ty(&Ty::Named(crate::link::CORE_MAP.into(), vec![(**k).clone(), (**v).clone()])),
            Ty::Range(t) => format!("nz::Range<{}>", ty(t)),
            Ty::Atomic(t) => format!("nz::Atomic<{}>", ty(t)),
            Ty::Future(t) => format!("nz::Fut<{here}, {}>", ty(t)),
            Ty::Tasks(t) => format!("nz::Tasks<{here}, {}>", ty(t)),
            Ty::Option(t) => format!("Option<{}>", ty(t)),
            Ty::Result(a, b) => format!("Result<{}, {}>", ty(a), ty(b)),
            Ty::Tuple(ts) if self.is_last_first(ts) => format!("nz::Tuple{}<{}>", ts.len(), all(ts)),
            Ty::Tuple(ts) => format!("({},)", all(ts)),
            Ty::Named(n, _) if n.starts_with("Rust.") => all_last(&self.rust_ty(&self.crates.inside(t)), here),
            Ty::Named(n, _) if is_dyn(n) => {
                let args = match self.with_behind.get(t) {
                    Some(has_here) => lifetimes.args(*has_here),
                    None if self.program.holds(t) => format!("<{here}>"),
                    None => String::new(),
                };

                format!("dyn {}{args}", rust_name(n))
            }
            Ty::Named(..) => match self.names.get(t) {
                Some(name) if self.with_behind.contains_key(t) => {
                    format!("{name}{}", lifetimes.args(self.with_behind[t]))
                }
                Some(name) if self.program.holds(t) => format!("{name}<{here}>"),
                Some(name) => format!("{name}{}", angled(&generics(t))),
                None => "()".into(),
            },
            Ty::Stored(f) => {
                let Ty::Fn(ps, r) = &**f else { unreachable!() };
                let is_changing = self.program.changing_stored.contains(t);
                let (sync, name) = if is_changing { ("", "FnMut") } else { ("Sync + ", "Fn") };

                if !self.program.holds(r) {
                    let call = self.call_type(name, ps, r, Lifetimes::all("'_"));
                    return format!("nz::Stored<dyn {sync}{call} + {here}>");
                }

                // What it gives can hold borrows of its arguments, or if those are none, of
                // what it captures.
                if ps.iter().any(|t| lends(self.program, t)) {
                    return format!("nz::Stored<dyn {sync}{} + {here}>", self.lending_call(name, ps, r));
                }

                self.stored_type(t, here, || {
                    let call = self.call_type(name, ps, r, Lifetimes::all("'a"));
                    format!("nz::Stored<dyn {sync}{call} + 'a>")
                })
            }
            Ty::Fn(ps, r) => format!("dyn Sync + {}", self.call_type("Fn", ps, r, lifetimes)),
            Ty::Ref(t) if matches!(**t, Ty::Fn(..)) => format!("{}({})", borrow(here), ty(t)),
            Ty::Ref(of) if is_wide(t) => wide(here, &**of, &ty),
            Ty::Ref(t) => format!("{}{}", borrow(here), ty(t)),
            Ty::RefMut(of) if matches!(**of, Ty::Fn(..)) => {
                let Ty::Fn(ps, r) = &**of else { unreachable!() };
                format!("{}mut (dyn {})", borrow(here), self.call_type("FnMut", ps, r, lifetimes))
            }
            Ty::RefMut(t) if self.program.holds(t) => {
                format!("{}mut {}", borrow(lifetimes.lent), self.ty_with(t, Lifetimes::all(lifetimes.behind)))
            }
            Ty::RefMut(t) => format!("{}mut {}", borrow(here), ty(t)),
            Ty::Ptr(t, mutable) => format!("*{} {}", if *mutable { "mut" } else { "const" }, ty(t)),
        }
    }
    /// The name of a type for stored functions, because Rust knows no `Fn() -> &'_ String`.
    fn stored_type(&self, t: &Ty, here: &str, written: impl Fn() -> String) -> String {
        let types = generics(t);
        let known = self.stored_types.borrow().iter().find(|s| s.0 == *t).map(|s| s.1.clone());

        let name = known.unwrap_or_else(|| {
            let written = written();
            let name = self.stored_names.borrow_mut().add("Stored_", &t.to_string());
            self.stored_types.borrow_mut().push((t.clone(), name.clone(), written));
            name
        });

        let args: Vec<_> = [here.to_string()].into_iter().chain(types).collect();
        format!("{name}{}", angled(&args))
    }
    /// The type of a Vector's items as if their borrows lasted forever, which
    /// `nz::Borrows` needs. None if there are no borrows in them.
    fn lasting_items(&self, t: &Ty) -> Option<String> {
        self.program.holds(t).then(|| self.ty_with(t, Lifetimes::all("'static")))
    }
    /// Rust code for a new Vector, as the type that `ty` gives it.
    fn new_vector(&self, items: &Ty, code: String) -> String {
        match self.lasting_items(items) {
            Some(items) => format!("nz::borrows::<_, {items}>({code})"),
            None => code,
        }
    }
    /// Can threads share this value? A program's own pointers may not allow it. `None` if a
    /// value of a Rust crate is in it: only `rustc` knows then.
    fn is_shareable(&self, t: &Ty, seen: &mut Vec<Ty>) -> Option<bool> {
        if seen.contains(t) {
            return Some(true);
        }

        seen.push(t.clone());
        let mut all = |types: &[&Ty]| {
            let each: Vec<_> = types.iter().map(|t| self.is_shareable(t, seen)).collect();
            [Some(false), None].into_iter().find(|t| each.contains(t)).unwrap_or(Some(true))
        };

        match t {
            Ty::Vector(t) | Ty::Option(t) | Ty::Range(t) | Ty::Ref(t) | Ty::RefMut(t) => all(&[t]),
            Ty::Map(a, b) | Ty::Result(a, b) => all(&[a, b]),
            Ty::Tuple(ts) => all(&ts.iter().collect::<Vec<_>>()),
            Ty::Named(n, _) if n.starts_with("Rust.") => None,
            Ty::Named(n, args) if crate::link::owns_items(n) => all(&args.iter().collect::<Vec<_>>()),
            Ty::Named(..) => match self.types.get(t).map(|def| &def.kind) {
                Some(TypeKind::Struct(fields)) => all(&fields.iter().map(|f| &f.ty).collect::<Vec<_>>()),
                Some(TypeKind::Enum(vs)) => all(&vs.iter().flat_map(|v| &v.fields).map(|f| &f.ty).collect::<Vec<_>>()),
                None => Some(false),
            },
            Ty::Unit | Ty::Bool | Ty::Char | Ty::Int(_) | Ty::Float(_) | Ty::Lanes(..) => Some(true),
            Ty::Str | Ty::Error | Ty::Atomic(_) => Some(true),
            Ty::Ptr(..) | Ty::Param(_) | Ty::Stored(_) | Ty::Fn(..) | Ty::Future(_) | Ty::Tasks(_) => Some(false),
        }
    }
    /// Lets threads have a type of the library with a pointer in it.
    fn on_threads(&mut self, t: &TypeDef) {
        let Ty::Named(source, args) = &t.ty else { return };
        let is_mutex = crate::link::is_mutex(t);

        if !is_mutex && !crate::link::owns_items(source) {
            return;
        }

        let here = self.ty(&t.ty);

        match self.is_shareable(&t.ty, &mut Vec::new()) {
            // The parts of a `Mutex` say it already.
            Some(true) if is_mutex => {}
            Some(true) => put!(self, "unsafe impl Send for {here} {{}}\nunsafe impl Sync for {here} {{}}\n"),
            Some(false) => {}
            None => {
                let item = self.ty_with(&args[0], Lifetimes::all("'a"));
                // Rust refuses a bound that is wrong for a type, but not with a `for<'a>`.
                let mut can = |what: &str, item_can: &str| {
                    put!(self, "unsafe impl {what} for {here} where for<'a> {item}: {item_can} {{}}\n");
                };

                if is_mutex {
                    // One thread at a time has what is in it.
                    can("Sync", "Send");
                } else {
                    can("Send", "Send");
                    can("Sync", "Sync");
                }
            }
        }
    }

    /// `dyn Shape`: a Rust trait with its methods.
    fn dyn_type(&mut self, d: &DynType) {
        let Ty::Named(name, _) = &d.ty else { return };
        // The lifetimes of the trait have the names that they have in the type of `self`.
        let inside = Lifetimes { here: "'in0", lent: "'mu0", behind: "'at0" };

        let args = match self.with_behind.get(&d.ty) {
            Some(has_here) => inside.args(*has_here),
            None if self.program.holds(&d.ty) => "<'in0>".into(),
            None => String::new(),
        };

        let name = rust_name(name);
        put!(self, "trait {name}{args}: nz::Show + Sync {{\n");
        let heads: Vec<String> = d.methods.iter().map(|m| self.dyn_method(m, &args)).collect();

        for head in &heads {
            put!(self, "    {head};\n");
        }

        put!(self, "}}\n");

        for (of, calls) in &d.impls {
            let ty = if args.is_empty() { self.ty(of) } else { self.ty_with(of, inside) };
            put!(self, "impl{args} {name}{args} for {ty} {{\n");

            for ((m, head), (call, params)) in d.methods.iter().zip(&heads).zip(calls) {
                let args = m.params.iter().zip(params).enumerate().map(|(i, (given, needed))| match i {
                    0 if matches!(needed, Ty::Ref(_) | Ty::RefMut(_)) => "self".to_string(),
                    0 => "*self".to_string(),
                    _ if matches!((given, needed), (Ty::Ref(_), Ty::RefMut(_))) => format!("&mut &*p{i}"),
                    _ if given == needed => format!("p{i}"),
                    _ if is_wide(needed) => format!("nz::lend(&p{i})"),
                    _ => format!("&p{i}"),
                });
                let args = args.collect::<Vec<_>>().join(", ");
                put!(self, "    {head} {{ ");
                self.calls.extend(self.written.get(call.as_str()).map(|name| (self.out.len(), None, *name)));
                put!(self, "{call}({args}) }}\n");
            }

            put!(self, "}}\n");
        }

        put!(self, "\n");
    }
    /// `of_trait` has the lifetimes that the trait declares.
    fn dyn_method(&self, m: &DynMethod, of_trait: &str) -> String {
        let f = self.program.fns.get(&m.call).unwrap();
        let all = self.lifetimes(f);
        let names = all.iter().map(|l| l.split(':').next().unwrap());
        let names: Vec<_> = names.filter(|l| !of_trait.contains(l)).map(String::from).collect();
        let bounds: Vec<_> = all.iter().filter(|l| l.contains(':')).map(|l| l.as_str()).collect();
        let bounds = if bounds.is_empty() { String::new() } else { format!(" where {}", bounds.join(", ")) };
        let itself = if self.is_named(f, 0, false) { "'p0 " } else { "" };
        let is_mut = if matches!(m.params[0], Ty::RefMut(_)) { "mut " } else { "" };
        let params: String =
            m.params.iter().enumerate().skip(1).map(|(i, t)| format!(", p{i}: {}", self.param_type(f, i, t))).collect();
        let ret = self.returned(f);
        format!("fn m_{}{}(&{itself}{is_mut}self{params}) -> {ret}{bounds}", m.name, angled(&names))
    }

    fn type_def(&mut self, t: &TypeDef) {
        let name = self.names[&t.ty].clone();
        let Ty::Named(source, _) = &t.ty else { return };

        self.on_threads(t);

        let is_string = source == crate::link::CORE_STRING;
        let source = crate::link::short_name(source);
        let params = generics(&t.ty);
        let holds = self.program.holds(&t.ty);
        let (lifetimes, long) = self.lifetimes_of(&t.ty);
        let args = if holds { lifetimes.clone() } else { angled(&params) };
        let bounded = |bound: &str| {
            if holds {
                return lifetimes.clone();
            }

            angled(&params.iter().map(|p| format!("{p}: {bound}")).collect::<Vec<_>>())
        };
        // Functions in modules use these as well as those beside them.
        let inline = if self.has_parts { "#[inline] " } else { "" };
        // A type with a destructor is never copied field by field: that would
        // run it twice.
        let mut derives = vec![];

        if t.clone.is_none() && t.drop.is_none() && t.cloneable {
            derives.push("Clone");
        } else {
            let body = match &t.clone {
                Some(f) => format!(
                    "{f}({})",
                    if t.copy {
                        "*self"
                    } else if lends_wide(&t.ty) {
                        "nz::lend(self)"
                    } else {
                        "self"
                    }
                ),
                None if !t.cloneable => {
                    format!("nz::trap(\"a `{source}` can't be copied: it holds a Rust value without `Clone`\", \"\")")
                }
                None => {
                    format!("nz::trap(\"a `{source}` can't be copied: it has a destructor and no `impl Clone`\", \"\")")
                }
            };

            let bounds = bounded("Clone");
            put!(self, "impl{bounds} Clone for {name}{args} {{ {inline}fn clone(&self) -> Self {{ {body} }} }}\n");
        }

        if let Some(f) = &t.drop {
            put!(self, "impl{args} Drop for {name}{args} {{ {inline}fn drop(&mut self) {{ {f}(self) }} }}\n");
        }

        if t.copy {
            derives.push("Copy");
        }

        let both = match t.copy {
            true => "*self, *o",
            false if lends_wide(&t.ty) => "nz::lend(self), nz::lend(o)",
            false => "self, o",
        };

        if let Some(f) = &t.eq {
            let (partial, whole) = (bounded("PartialEq"), bounded("Eq"));
            put!(
                self,
                "impl{partial} PartialEq for {name}{args} {{ {inline}fn eq(&self, o: &Self) -> bool {{ {f}({both}) }} }}\n"
            );
            put!(self, "impl{whole} Eq for {name}{args} {{}}\n");
        }

        if let Some(f) = &t.cmp {
            let (partial, whole) = (bounded("PartialOrd"), bounded("Ord"));
            put!(self, "impl{partial} PartialOrd for {name}{args} {{ {inline}fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {{ Some({f}({both}).cmp(&0)) }} }}\n");
            put!(self, "impl{whole} Ord for {name}{args} {{ {inline}fn cmp(&self, o: &Self) -> std::cmp::Ordering {{ {f}({both}).cmp(&0) }} }}\n");
        }

        for (tr, rust) in [("Eq", "PartialEq"), ("Ord", "PartialOrd"), ("Hash", "Hash")] {
            // The runtime has a faster `==` for a String.
            if t.deriving.iter().any(|d| d == tr) && !(is_string && tr == "Eq") {
                derives.push(rust);

                if tr != "Hash" {
                    // `Eq` and `Ord` themselves can't hold for floats.
                    if !self.has_float(t) {
                        derives.push(if tr == "Eq" { "Eq" } else { "Ord" });
                    }
                }
            }
        }

        // A type that is declared the other way round has its own `Ord`.
        let reversed: Vec<&str> = match &t.kind {
            TypeKind::Struct(_) => vec![""],
            TypeKind::Enum(vs) => vs.iter().map(|v| v.name.as_str()).collect(),
        };

        let all_derives = format!("#[derive({})]\n", derives.join(", "));
        let is_ordered = derives.contains(&"PartialOrd") && reversed.iter().any(|v| self.is_reversed(&t.ty, v));

        if is_ordered {
            derives.retain(|d| !d.ends_with("Ord"));
        }

        let derives = format!("#[derive({})]\n", derives.join(", "));

        match &t.kind {
            TypeKind::Struct(fields) => {
                let is_map = matches!(&t.ty, Ty::Named(n, _) if n == crate::link::CORE_MAP);
                let mut inside = "self.".to_string();
                // `lib.rs` has a type around it.
                let seen = if self.crates.is_hidden(&t.ty) { "pub(super) " } else { "" };

                if is_ordered {
                    let of = if is_boxed(fields) { format!("{name}_parts") } else { name.clone() };
                    self.orders(t, &of, &args);
                }

                if is_boxed(fields) {
                    // The type itself is the box: a `Node?` in it needs no more
                    // memory than a pointer, and `&node.left` is a `&Option<Node>`.
                    put!(self, "{all_derives}{seen}struct {name}{args} {{ parts: Box<{name}_parts{args}> }}\n");
                    put!(self, "{derives}struct {name}_parts{args} {{\n");
                    inside += "parts.";
                } else {
                    put!(self, "{derives}{seen}struct {name}{args} {{\n");
                }

                let is_reversed = self.is_reversed(&t.ty, "");

                for i in 0..fields.len() {
                    let f = &fields[if is_reversed { fields.len() - 1 - i } else { i }];
                    let ty = self.ty_with(&f.ty, long);

                    let ty = match &f.ty {
                        _ if nonzero(&t.ty) => "std::num::NonZeroU32".into(),
                        Ty::Ptr(of, _) if is_start(&t.ty, &f.name) => {
                            format!("std::ptr::NonNull<{}>", self.ty_with(of, long))
                        }
                        Ty::Ptr(of, _) if is_entry_start(&t.ty, &f.name) => {
                            format!("*const {}", self.ty_with(of, long))
                        }
                        _ if is_map && holds && f.name == "entries" => {
                            let Ty::Named(_, kv) = &t.ty else { unreachable!() };
                            let (k, v) = (self.ty_with(&kv[0], long), self.ty_with(&kv[1], long));
                            format!("nz::Kept<{ty}, {}, ({k}, {v})>", self.ty_with(&f.ty, Lifetimes::all("'static")))
                        }
                        _ => ty,
                    };

                    put!(self, "    f_{}: {ty},\n", f.name);
                }

                if !params.is_empty() {
                    put!(self, "    items: std::marker::PhantomData<({},)>,\n", params.join(", "));
                }

                if is_map {
                    let Ty::Named(_, kv) = &t.ty else { unreachable!() };
                    self.map_glue(&name, &kv[0], &kv[1]);
                    return;
                }

                if matches!(&t.ty, Ty::Named(n, _) if crate::link::is_single(n)) {
                    put!(self, "}}\n\n");
                    return;
                }

                let bounds = bounded("nz::Show");

                if is_duration(&t.ty) {
                    put!(self, "}}\nimpl nz::Length for {name} {{\n");
                    put!(self, "    fn nanos(self) -> u64 {{ self.f_nanos }}\n");
                    put!(self, "    fn of(f_nanos: u64) -> Self {{ {name} {{ f_nanos }} }}\n");
                }

                put!(self, "}}\nimpl{bounds} nz::Show for {name}{args} {{\n    fn debug(&self, out: &mut String) {{\n        out.push_str(\"{source} {{ \");\n");
                self.show_fields(fields, |f| format!("{inside}f_{}{}", f.name, start_as_ptr(&t.ty, &f.name)));
                put!(self, "        out.push_str(\" }}\");\n    }}\n}}\n\n");
            }
            TypeKind::Enum(variants) => {
                for v in variants.iter().filter(|v| is_boxed(&v.fields)) {
                    let tys: Vec<String> = v.fields.iter().map(|f| self.ty_with(&f.ty, long)).collect();
                    let fields = self.declared(&t.ty, &v.name, &tys);
                    let end = if self.is_reversed(&t.ty, &v.name) { "" } else { ";" };
                    put!(self, "{derives}struct {name}_{}{args}{fields}{end}\n", v.name);

                    if is_ordered {
                        self.orders(t, &format!("{name}_{}", v.name), &args);
                    }
                }

                if is_ordered {
                    self.orders(t, &name, &args);
                }

                put!(self, "{derives}enum {name}{args} {{\n");

                for v in variants {
                    let tys: Vec<String> = v.fields.iter().map(|f| self.ty_with(&f.ty, long)).collect();

                    let payload = match is_boxed(&v.fields) {
                        true => format!("(Box<{name}_{}{args}>)", v.name),
                        false => self.declared(&t.ty, &v.name, &tys),
                    };

                    put!(self, "    V_{}{payload},\n", v.name);
                }

                put!(self, "}}\nimpl{args} nz::Show for {name}{args} {{\n    fn debug(&self, out: &mut String) {{\n        match self {{\n");

                for v in variants {
                    let mut names: Vec<String> = (0..v.fields.len()).map(|i| format!("p{i}")).collect();
                    let mut parts = names.clone();

                    if is_boxed(&v.fields) {
                        let p = if self.is_reversed(&t.ty, &v.name) { "p" } else { "" };
                        parts = (0..v.fields.len()).map(|i| format!("(&parts.{p}{i})")).collect();
                        names = vec!["parts".into()];
                    }

                    let payload = self.variant_parts(&t.ty, v, &names);
                    put!(self, "        {name}::V_{}{payload} => {{\n        out.push_str(\"{}\");\n", v.name, v.name);

                    if v.record {
                        put!(self, "        out.push_str(\" {{ \");\n");
                        let mut i = 0;
                        self.show_fields(&v.fields, |_| {
                            i += 1;
                            parts[i - 1].clone()
                        });
                        put!(self, "        out.push_str(\" }}\");\n");
                    } else {
                        for n in parts {
                            put!(self, "        nz::payload({n}, out);\n");
                        }
                    }

                    put!(self, "        }}\n");
                }

                let compound: Vec<String> = variants
                    .iter()
                    .filter(|v| !v.record && !v.fields.is_empty())
                    .map(|v| format!("{name}::V_{} {{ .. }}", v.name))
                    .collect();
                let compound = if compound.is_empty() {
                    "false".to_string()
                } else {
                    format!("matches!(self, {})", compound.join(" | "))
                };

                put!(self, "        }}\n    }}\n    fn compound(&self) -> bool {{ {compound} }}\n}}\n\n");
            }
        }
    }
    /// What loops, `{:?}` and `Default` need of the Map in
    /// `std/core/map.nz`.
    fn map_glue(&mut self, name: &str, k: &Ty, v: &Ty) {
        let kv = [k, v];
        let of = Ty::Named(crate::link::CORE_MAP.into(), vec![k.clone(), v.clone()]);
        let (args, long) = self.lifetimes_of(&of);
        let [entry, owned] = [["k", "v"], ["e.f_key", "e.f_value"]]
            .map(|parts| self.tuple(&[k.clone(), v.clone()], &parts.map(String::from)));
        let item = self.ty_with(&Ty::Tuple(vec![k.clone(), v.clone()]), long);
        let (map, v) = (self.types[&of], self.ty_with(v, long));
        // Its entries, and their memory.
        let entries = field(map, "entries");
        let [block, table] = ["block", "table"].map(|f| self.names[&field(self.types[&entries], f)].clone());
        let words = self.names[&field(self.types[&field(self.types[&entries], "table")], "words")].clone();
        let entries = self.names[&entries].clone();
        // A `&String` in the Map can outlive it.
        let [key, value] = kv.map(|t| self.lasting(&t.clone().by_ref(), "'_", long));
        let [lent_key, lent_value] = [0, 1].map(|i| {
            let part = ["&e.f_key", "&e.f_value"][i];
            if lends_wide(kv[i]) {
                format!("nz::lend({part})")
            } else {
                part.to_string()
            }
        });
        put!(
            self,
            "}}
impl{args} {name}{args} {{
    fn iter(&self) -> impl Iterator<Item = ({key}, {value})> {{
        let e = &self.f_entries;
        // SAFETY: these are the entries that are there, and `self` is borrowed as long.
        nz::places(e.f_end, e.gaps()).map(|i| unsafe {{ &*e.f_block.f_start.add(i) }}).map(|e| ({lent_key}, {lent_value}))
    }}
    fn iter_mut(&mut self) -> impl Iterator<Item = ({key}, &mut {v})> {{
        let e = &self.f_entries;
        // SAFETY: as in `iter`, and each one is lent once.
        nz::places(e.f_end, e.gaps()).map(|i| unsafe {{ &mut *e.f_block.f_start.cast_mut().add(i) }}).map(|e| ({lent_key}, &mut e.f_value))
    }}
    fn into_iter(self) -> impl Iterator<Item = {item}> {{
        let e = std::mem::ManuallyDrop::new(self.f_entries);
        // SAFETY: nothing else uses or drops what `e` has, and these two free all of it.
        let _table = unsafe {{ std::ptr::read(&e.f_table) }};
        unsafe {{ nz::together(e.f_block.f_start.cast_mut(), e.f_block.f_size, e.f_end, e.gaps()) }}.map(|e| {owned})
    }}
}}
impl{args} {entries}{args} {{
    fn gaps(&self) -> &[u64] {{
        let words = &self.f_table.f_words;
        // SAFETY: a table fills all of its words.
        let words = unsafe {{ std::slice::from_raw_parts(words.f_start.as_ptr(), words.f_size) }};
        nz::gaps(words, self.f_table.f_last_group)
    }}
}}
impl{args} Default for {name}{args} {{
    fn default() -> Self {{
        let f_block = {block} {{ f_start: std::ptr::dangling(), f_size: 0 }};
        let f_table = {table} {{ f_words: {words} {{ f_start: std::ptr::NonNull::dangling(), f_size: 0 }}, f_seed: 0, f_last_group: 0 }};
        {name} {{ f_entries: {entries} {{ f_block, f_end: 0, f_table }}.into() }}
    }}
}}
impl{args} nz::Show for {name}{args} {{
    fn debug(&self, out: &mut String) {{ nz::show_map(self.iter(), out) }}
}}

"
        );

        if let Some(insert) = self.filled_maps.get(&of) {
            put!(
                self,
                "impl{args} FromIterator<{item}> for {name}{args} {{
    fn from_iter<I: IntoIterator<Item = {item}>>(items: I) -> Self {{
        let mut map = Self::default();
        for {entry} in items {{ {insert}(&mut map, k, v); }}
        map
    }}
}}

"
            );
        }
    }
    fn has_float(&self, t: &TypeDef) -> bool {
        fn float(t: &Ty) -> bool {
            match t {
                Ty::Float(_) => true,
                Ty::Vector(t) | Ty::Option(t) | Ty::Range(t) => float(t),
                Ty::Map(a, b) | Ty::Result(a, b) => float(a) || float(b),
                Ty::Tuple(ts) => ts.iter().any(float),
                _ => false,
            }
        }

        match &t.kind {
            TypeKind::Struct(fs) => fs.iter().any(|f| float(&f.ty)),
            TypeKind::Enum(vs) => vs.iter().any(|v| v.fields.iter().any(|f| float(&f.ty))),
        }
    }
    fn show_fields(&mut self, fields: &[Field], mut place: impl FnMut(&Field) -> String) {
        for (i, f) in fields.iter().enumerate() {
            let sep = if i == 0 { "" } else { ", " };
            let p = place(f);
            put!(self, "        out.push_str(\"{sep}{}: \");\n        {p}.debug(out);\n", f.name);
        }
    }

    // ------------------------------------------------------------- functions

    fn function(&mut self, f: &'a Function) {
        let start = self.out.len();
        self.counter = 0;
        self.behind.clear();
        self.current = &f.name;
        self.closures = &f.closures;
        let mut generics = self.lifetimes(f);
        let types = f.generics.iter().map(|(p, bounds)| {
            let bounds: Vec<&str> = bounds.iter().map(|b| rust_trait(b)).collect();

            if bounds.is_empty() {
                p.clone()
            } else {
                format!("{p}: {}", bounds.join(" + "))
            }
        });
        self.generics = types.collect();
        generics.extend(self.generics.clone());

        // As a call, every push reads and writes the length in memory. That makes a loop
        // of them 2.5 times slower.
        if matches!(f.name.as_str(), "string_push" | "string_push_wide") {
            self.out.push_str("#[inline(always)]\n");
        }

        // `expr` gives a Vector of borrows another type, for the whole body at once.
        let early = early::find(f).filter(|_| !matches!(&f.ret, Ty::Vector(t) if self.program.holds(t)));

        if let Some(early) = &early {
            self.out.push_str("#[inline(always)]\n");
            self.signature(f, "", &generics);
            put!(self, "if ");
            self.expr(early.test);
            put!(self, " {{ return ");
            self.expr(early.end);
            let names: Vec<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
            put!(self, " }}\n{}_rest({})\n}}\n\n", f.name, names.join(", "));
        }

        self.signature(f, if early.is_some() { "_rest" } else { "" }, &generics);

        match early.map(|early| early.rest) {
            None => self.expr(&f.body),
            Some(early::Rest::Else(x)) => self.expr(x),
            Some(early::Rest::After(stmts, last)) => self.block(stmts, last),
        }

        put!(self, "\n}}\n\n");
        self.map.push((start..self.out.len(), f.span.clone()));
    }

    fn signature(&mut self, f: &Function, end_of_name: &str, generics: &[String]) {
        let visible = if self.has_parts { "pub(crate) " } else { "" };
        let is_async = if f.is_async { "async " } else { "" };
        put!(self, "{visible}{is_async}fn {}{end_of_name}{}(", f.name, angled(generics));

        for (i, (n, t)) in f.params.iter().enumerate() {
            put!(self, "mut {n}: {}, ", self.param_type(f, i, t));
        }

        if self.program.refusing.contains(&f.name) {
            put!(self, "at: &str");
        }

        put!(self, ") -> {} {{\n", self.returned(f));
    }

    fn block(&mut self, stmts: &[Stmt], last: Option<&Expr>) {
        put!(self, "{{\n");

        for s in stmts {
            let start = self.out.len();
            self.stmt(s);

            let from = match s {
                Stmt::Let { value, .. } => &value.span,
                Stmt::Assign(place, _) => &place.span,
                Stmt::Update(_, _, _, span, _) => span,
                Stmt::While(test, _) => &test.span,
                Stmt::For {
                    iter: Iter::Range(x, ..) | Iter::Items(x) | Iter::User(x, _) | Iter::Rust(x, _), ..
                } => &x.span,
                Stmt::Expr(x) => &x.span,
            };
            self.statements.push((start..self.out.len(), from.clone()));
        }

        if let Some(x) = last {
            self.expr(x);
        }

        put!(self, "\n}}");
    }

    fn main(&mut self, p: &Program) {
        put!(self, "/// The name of the program.\nconst HIDDEN_ARGUMENTS: usize = 1;\nconst USES_CRATES: bool = {};\n", p.crates.is_used());
        put!(self, "fn main() {{\n    nz::start(|| {{\n");
        let is_switch = |a: &MainArg| a.flag && a.ty == Ty::Bool;
        let parameters: Vec<_> = (p.args.iter())
            .map(|a| usage::Parameter {
                name: &a.name,
                docs: &a.docs,
                is_flag: a.flag,
                may_be_missing: a.default.is_some() || matches!(a.ty, Ty::Option(_)),
                is_switch: is_switch(a),
            })
            .collect();

        if parameters.is_empty() {
            put!(self, "        nz::check_arguments();\n");
        } else {
            let (usage, help) = (usage::usage(&parameters), usage::help(&p.about, &parameters));
            let flags = p.args.iter().filter(|a| a.flag);
            let flags: Vec<String> = flags
                .map(|a| format!("nz::arguments::Flag {{ name: {:?}, is_switch: {} }}", a.name, is_switch(a)))
                .collect();
            let texts = format!("nz::arguments::Texts {{ usage: {usage:?}, help: {help:?} }}");
            put!(
                self,
                "        let mut args = nz::Args::read::<{}>(&{texts}, &[{}]);\n",
                !flags.is_empty(),
                flags.join(", ")
            );
        }

        for (i, a) in p.args.iter().enumerate() {
            let ty = self.ty(&a.ty);
            put!(self, "        let a{i}: {ty} = ");

            match &a.default {
                Some(d) => {
                    let given = if matches!(a.ty, Ty::Option(_)) { "given @ Some(_) => given" } else { "Some(x) => x" };
                    put!(self, "match args.flag({:?}) {{ {given}, None => ", a.name);
                    self.expr(d);
                    put!(self, " }};\n");
                }
                None if matches!(a.ty, Ty::Option(_)) => put!(self, "args.flag({:?});\n", a.name),
                None if a.flag => put!(self, "args.required({:?});\n", a.name),
                None if matches!(a.ty, Ty::Vector(_)) => put!(self, "args.rest();\n"),
                None => put!(self, "args.positional();\n"),
            }
        }

        let args: Vec<String> = (0..p.args.len()).map(|i| format!("a{i}")).collect();
        let start = start(p, &p.main, &args.join(", "));
        put!(self, "        {start};\n    }});\n}}\n\n");
    }

    /// The test with the number that the program is given.
    fn tests(&mut self, p: &Program) {
        put!(self, "/// The name of the program, the number of the test, and what `Test.check` is asked for.\nconst HIDDEN_ARGUMENTS: usize = 3;\nconst USES_CRATES: bool = {};\n", p.crates.is_used());
        put!(self, "fn main() {{\n    nz::start(|| {{\n        match std::env::args().nth(1).as_deref() {{\n");

        for (i, name) in p.tests.iter().enumerate() {
            put!(self, "            Some(\"{i}\") => {},\n", start(p, name, ""));
        }

        put!(self, "            _ => {{}}\n        }}\n    }});\n}}\n\n");
    }

    // ------------------------------------------------------------- statements

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { pat: Pat::Bind(n, t, false), value, else_: None } => {
                self.declare_borrowed(value);
                put!(self, "let mut {n}");

                if !matches!(t, Ty::Fn(..)) {
                    let ty = self.ty(t);
                    put!(self, ": {ty}");
                }

                put!(self, " = ");
                self.expr(value);
                put!(self, ";\n");
            }
            Stmt::Let { pat, value, else_ } => {
                self.declare_borrowed(value);
                let v = self.fresh("let_");
                put!(self, "let mut {v} = ");
                self.expr(value);
                put!(self, ";\n");
                let (held, look) = held(&value.ty, &v);

                if let Some(e) = else_ {
                    let test = self.test(pat, &look);
                    put!(self, "if !({test}) {{ ");
                    self.expr(e);
                    put!(self, " }}\n");
                }

                self.binds(pat, held, &v);
            }
            Stmt::Assign(place, value) => {
                // The new value first: it may read the place.
                self.declare_borrowed(value);
                let v = self.fresh("new_");
                put!(self, "let {v} = ");
                self.expr(value);
                put!(self, ";\n");
                self.place_mut(place);

                match &place.kind {
                    Kind::Field(of, n) if is_start(&of.ty, n) => put!(self, " = nz::start_of({v});\n"),
                    _ => put!(self, " = {v};\n"),
                }
            }
            Stmt::Update(place, op, value, span, fits) => {
                let v = self.fresh("by_");
                put!(self, "let {v} = ");
                self.expr(value);
                put!(self, ";\n");
                let p = self.fresh("place_");
                // As in a hole of a text, the place may be behind a lock.
                put!(self, "match &mut ");
                self.place_mut(place);
                let (before, between, after) = self.arith(*op, &place.ty, span, *fits);
                put!(self, " {{ {p} => *{p} = {before}*{p}{between}{v}{after} }};\n");
            }
            Stmt::For { par: true, pat, iter, body } => self.par_for(pat, iter, body),
            Stmt::For { pat, iter, body, .. } => {
                let v = self.fresh("item_");
                let label = self.fresh("'loop_");
                let places = rooms::find(pat, iter, body);
                let head = if places.is_empty() { format!("{label}: for {v} in ") } else { "match ".into() };
                let mut first = String::new();

                let ty = match iter {
                    Iter::Range(a, b, inclusive) => {
                        put!(self, "{head}");
                        self.expr(a);
                        put!(self, "{}", if *inclusive { "..=" } else { ".." });
                        self.expr(b);
                        a.ty.clone()
                    }
                    Iter::Items(x) => {
                        put!(self, "{head}");
                        let start = self.out.len();
                        put!(self, "(");

                        match &x.kind {
                            // `for x in [a, b]` needs no memory of its own.
                            Kind::Vector(xs) if !xs.is_empty() => {
                                put!(self, "[");
                                self.list(xs);
                                put!(self, "]");
                            }
                            _ => self.expr(x),
                        }

                        let (how, ty) = match (&x.ty, x.ty.strip()) {
                            (Ty::Ref(_), Ty::Vector(t)) => (".0.iter()", (**t).clone().by_ref()),
                            (Ty::RefMut(_), Ty::Vector(t)) => (".iter_mut()", Ty::RefMut(t.clone())),
                            (Ty::Ref(_), Ty::Map(..)) => (".iter()", Ty::Unit),
                            (Ty::RefMut(_), Ty::Map(..)) => (".iter_mut()", Ty::Unit),
                            (_, Ty::Range(t)) => (".iter()", (**t).clone()),
                            _ => (".into_iter()", Ty::Unit),
                        };

                        put!(self, "){how}");
                        self.map.push((start..self.out.len(), x.span.clone()));
                        ty
                    }
                    Iter::Rust(x, item) => {
                        put!(self, "{label}: for {v} in ");
                        self.expr(x);
                        let converted = self.take(&v, item);
                        first = format!("let {v} = {converted};\n");
                        Ty::Unit
                    }
                    Iter::User(x, next) => {
                        let it = self.fresh("iter_");
                        put!(self, "let mut {it} = ");
                        self.expr(x);
                        put!(self, ";\n{label}: while let Some({v}) = {next}(&mut {it})");
                        Ty::Unit
                    }
                };

                // What the items borrow lives until the end of the `match`.
                if !places.is_empty() {
                    let rounds = self.fresh("rounds_");
                    put!(self, " {{ {rounds} => {{\n");
                    self.rooms_for(&places, &rounds);
                    put!(self, "{label}: for {v} in {rounds}");
                }

                put!(self, " {{\n{first}");
                let (held, _) = held(&ty, &v);
                self.binds(pat, held, &v);
                self.loops.push(label);
                self.expr(body);
                self.loops.pop();
                self.rooms.truncate(self.rooms.len() - places.len());
                put!(self, ";\n}}{}\n", if places.is_empty() { "" } else { " }}" });
            }
            Stmt::While(c, b) => {
                let label = self.fresh("'loop_");

                if let Kind::Bool(true) = c.kind {
                    put!(self, "{label}: loop {{\n");
                } else {
                    put!(self, "{label}: while ");
                    self.expr(c);
                    put!(self, " {{\n");
                }

                self.loops.push(label);
                self.expr(b);
                self.loops.pop();
                put!(self, ";\n}}\n");
            }
            Stmt::Expr(e) => {
                self.expr(e);
                put!(self, ";\n");
            }
        }
    }

    /// The body becomes a closure that several threads call.
    fn par_for(&mut self, pat: &Pat, iter: &Iter, body: &Expr) {
        let v = self.fresh("item_");
        let waits = awaits(&mut body.clone());
        let how = if waits { "_with_tasks" } else { "" };
        put!(self, "nz::par_for{how}(");
        let start = self.out.len();

        let ty = match iter {
            Iter::Range(a, b, inclusive) => {
                put!(self, "nz::Numbers::new(");
                self.expr(a);
                put!(self, ", ");
                self.expr(b);
                put!(self, ", {inclusive})");
                a.ty.clone()
            }
            Iter::Items(x) => {
                let slice = match (&x.ty, x.ty.strip()) {
                    (Ty::RefMut(_), Ty::Vector(_)) => "&mut ",
                    _ => "",
                };

                put!(self, "{slice}(");
                self.expr(x);

                let (how, ty) = match (&x.ty, x.ty.strip()) {
                    (Ty::Ref(_), Ty::Vector(t)) => (".0", (**t).clone().by_ref()),
                    (Ty::RefMut(_), Ty::Vector(t)) => ("[..]", Ty::RefMut(t.clone())),
                    (Ty::Ref(_), Ty::Map(..)) => (".iter().collect::<Vector<_>>()", Ty::Unit),
                    (Ty::RefMut(_), Ty::Map(..)) => (".iter_mut().collect::<Vector<_>>()", Ty::Unit),
                    (_, Ty::Map(..)) => (".into_iter().collect::<Vector<_>>()", Ty::Unit),
                    (_, Ty::Range(t)) => (".numbers()", (**t).clone()),
                    _ => ("", Ty::Unit),
                };

                put!(self, "){how}");
                self.map.push((start..self.out.len(), x.span.clone()));
                ty
            }
            Iter::User(x, next) => {
                self.out.truncate(start - format!("for{how}(").len());
                put!(self, "each{how}(");
                self.expr(x);
                put!(self, ", {next}");
                Ty::Unit
            }
            Iter::Rust(..) => unreachable!("reported while lowering"),
        };

        let (start, end) = if waits { ("nz::run(async ", ")") } else { ("", "") };
        put!(self, ", |{v}| {start}{{\n");
        let (held, _) = held(&ty, &v);
        self.binds(pat, held, &v);
        self.expr(body);
        put!(self, ";\n}}{end});\n");
    }

    // ------------------------------------------------------------- patterns

    /// A Rust pattern without names for a borrow of the value, and whether it
    /// fits only what the pattern fits. If not, `test` has the rest.
    fn rust_pat(&self, p: &Pat) -> (String, bool) {
        let rest = || ("_".to_string(), always_fits(p));

        match p {
            Pat::Wild | Pat::Bind(..) | Pat::Str(_) | Pat::Rust(..) | Pat::Slice { .. } => rest(),
            Pat::Bool(b) => (b.to_string(), true),
            Pat::Int(n) => (n.to_string(), true),
            Pat::Char(c) => (format!("{c:?}"), true),
            Pat::Range(start, end, inclusive) => {
                let dots = if *inclusive { "..=" } else { ".." };
                (format!("{}{dots}{}", self.rust_pat(start).0, self.rust_pat(end).0), true)
            }
            Pat::Deref(_, p) | Pat::As(p, _) => self.rust_pat(p),
            Pat::Tuple(ts, ps) => {
                let (parts, says_all) = all_parts(ps.iter().map(|p| self.rust_pat(p)));
                (self.tuple(ts, &parts), says_all)
            }
            Pat::Struct(ty, _) if self.has_box(ty) => rest(),
            Pat::Struct(ty, fs) => {
                let (parts, says_all) = all_parts(fs.iter().map(|(_, p)| self.rust_pat(p)));
                let fields = fs.iter().zip(parts).map(|((f, _), p)| format!("{}: {p}, ", field_name(ty, &f.name)));
                (format!("{} {{ {}.. }}", self.type_path(ty), fields.collect::<String>()), says_all)
            }
            Pat::Variant(ty, v, ps) if is_boxed(&v.fields) => {
                (format!("{}(_)", self.variant_path(ty, &v.name)), ps.iter().all(always_fits))
            }
            Pat::Variant(ty, v, ps) => {
                let (parts, says_all) = all_parts(ps.iter().map(|p| self.rust_pat(p)));
                (format!("{}{}", self.variant_path(ty, &v.name), self.variant_parts(ty, v, &parts)), says_all)
            }
        }
    }

    /// Rust code that tests a pattern, given code for a `&` to the value.
    fn test(&mut self, p: &Pat, r: &str) -> String {
        match p {
            Pat::Wild | Pat::Bind(..) => "true".into(),
            Pat::Bool(b) => format!("*({r}) == {b}"),
            Pat::Int(n) => format!("*({r}) == {n}"),
            Pat::Char(c) => format!("*({r}) == {c:?}"),
            Pat::Range(..) => format!("matches!(*({r}), {})", self.rust_pat(p).0),
            Pat::Str(s) => format!("({r}).as_str() == {s:?}"),
            Pat::Deref(_, p) => self.test(p, &format!("nz::behind({r})")),
            Pat::As(p, _) => self.test(p, r),
            Pat::Rust(t, p) => {
                let v = self.fresh("r");
                let test = self.test(p, &v);

                if test == "true" {
                    return test;
                }

                let x = self.take(&format!("({r})"), t);
                format!("{{ let {v} = &{x}; {test} }}")
            }
            Pat::Tuple(ts, ps) => {
                let p = if self.is_last_first(ts) { "p" } else { "" };
                self.all(ps.iter().enumerate().map(|(i, x)| (x, format!("&({r}).{p}{i}"))).collect())
            }
            Pat::Struct(ty, fs) => {
                self.all(fs.iter().map(|(f, p)| (p, format!("&({r}).{}", self.field_path(ty, &f.name)))).collect())
            }
            Pat::Variant(ty, v, ps) => {
                let mut names: Vec<String> = ps.iter().map(|_| self.fresh("t")).collect();
                let mut parts = names.clone();

                if is_boxed(&v.fields) {
                    names = vec![self.fresh("t")];
                    let p = if self.is_reversed(ty, &v.name) { "p" } else { "" };
                    parts = (0..ps.len()).map(|i| format!("&{}.{p}{i}", names[0])).collect();
                }

                let inner = self.all(ps.iter().zip(parts).collect());
                let path = self.variant_path(ty, &v.name);
                let payload = self.variant_parts(ty, v, &names);
                let guard = if inner == "true" { String::new() } else { format!(" if {inner}") };
                format!("matches!({r}, {path}{payload}{guard})")
            }
            Pat::Slice { before, open, after, .. } => {
                let n = before.len() + after.len();
                let mut parts = vec![format!("({r}).len() {} {n}", if *open { ">=" } else { "==" })];

                for (i, p) in before.iter().enumerate() {
                    parts.push(self.test(p, &format!("&({r})[{i}]")));
                }

                for (i, p) in after.iter().enumerate() {
                    parts.push(self.test(p, &format!("&({r})[({r}).len() - {}]", after.len() - i)));
                }

                parts.retain(|p| p != "true");
                parts.join(" && ")
            }
        }
    }
    fn all(&mut self, parts: Vec<(&Pat, String)>) -> String {
        let tests: Vec<String> = parts.into_iter().map(|(p, r)| self.test(p, &r)).filter(|t| t != "true").collect();

        if tests.is_empty() {
            "true".into()
        } else {
            tests.join(" && ")
        }
    }

    /// `let`s for a pattern that is known to match `v`, which is a value or
    /// a reference as `held` says.
    fn binds(&mut self, p: &Pat, held: Held, v: &str) {
        match p {
            Pat::Wild | Pat::Bool(_) | Pat::Int(_) | Pat::Char(_) | Pat::Range(..) | Pat::Str(_) => {}
            Pat::Rust(t, p) => {
                let by_ref = if held == Held::Own && matches!(t, RustTy::Ref(..)) { "&" } else { "" };
                let x = self.take(&format!("({by_ref}{v})"), t);
                let n = self.fresh("r");
                put!(self, "let {n} = {x};\n");
                self.binds(p, Held::Own, &n);
            }
            Pat::Bind(n, t, copy) => {
                let v = format!("{}{v}", if *copy { "*" } else { "" });
                let v = if is_wide(t) { format!("nz::lend({v})") } else { v };
                put!(self, "let mut {n} = {v};\n");
            }
            Pat::Deref(mutable, p) => match (held, mutable) {
                (Held::Own, true) => self.binds(p, Held::Mut, v),
                (Held::Own, false) => self.binds(p, Held::Ref, v),
                (_, true) => self.binds(p, Held::Mut, &format!("(&mut **{v})")),
                _ => self.binds(p, Held::Ref, &format!("nz::behind({v})")),
            },
            Pat::As(p, b) => {
                self.binds(p, held, v);
                self.binds(b, held, v);
            }
            Pat::Tuple(ts, ps) => {
                let names: Vec<String> = ps.iter().map(|_| self.fresh("b")).collect();
                put!(self, "let {} = {v};\n", self.tuple(ts, &names));
                self.binds_parts(ps.iter().zip(names).collect(), held);
            }
            Pat::Struct(ty, fs) => {
                let name = self.type_path(ty);
                let names: Vec<String> = fs.iter().map(|_| self.fresh("b")).collect();
                let fields: Vec<String> =
                    fs.iter().zip(&names).map(|((f, _), n)| format!("{}: {n}", field_name(ty, &f.name))).collect();
                let fields = fields.iter().map(|f| format!("{f},")).collect::<String>();

                if self.has_box(ty) {
                    let parts = unboxed(held, &format!("{v}.parts"));
                    put!(self, "let {name}_parts {{ {fields} .. }} = {parts};\n");
                } else {
                    put!(self, "let {name} {{ {fields} .. }} = {v};\n");
                }

                self.binds_parts(fs.iter().map(|f| &f.1).zip(names).collect(), held);
            }
            Pat::Variant(_, _, ps) if !ps.iter().any(binds_any) => {}
            Pat::Variant(_, var, _) if is_boxed(&var.fields) => {
                let b = self.open(p, v);
                self.binds_box(p, held, &b);
            }
            Pat::Variant(ty, var, ps) => {
                let names = self.names_for(ps);
                let path = self.variant_path(ty, &var.name);
                put!(self, "let {path}{} = {v} else {{ unreachable!() }};\n", self.variant_parts(ty, var, &names));
                self.binds_parts(ps.iter().zip(names).collect(), held);
            }
            Pat::Slice { before, rest, after, .. } => {
                if held == Held::Own {
                    let it = self.fresh("b");
                    put!(self, "let mut {it} = {v}.into_iter();\n");

                    for p in before {
                        let n = self.fresh("b");
                        put!(self, "let {n} = {it}.next().unwrap();\n");
                        self.binds(p, held, &n);
                    }

                    for p in after.iter().rev() {
                        let n = self.fresh("b");
                        put!(self, "let {n} = {it}.next_back().unwrap();\n");
                        self.binds(p, held, &n);
                    }

                    if let Some(p) = rest {
                        let n = self.fresh("b");
                        let list = format!("{it}.collect::<Vector<_>>()");
                        let list =
                            if let Pat::Bind(_, Ty::Vector(t), _) = &**p { self.new_vector(t, list) } else { list };
                        put!(self, "let {n} = {list};\n");
                        self.binds(p, held, &n);
                    }

                    return;
                }

                let mut v = v.to_string();

                if held == Held::Ref {
                    let items = self.fresh("b");
                    put!(self, "let {items} = nz::lend({v});\n");
                    v = format!("{items}.0");
                }

                for (i, p) in before.iter().enumerate() {
                    self.binds(p, held, &format!("(&{v}[{i}])"));
                }

                for (i, p) in after.iter().enumerate() {
                    self.binds(p, held, &format!("(&{v}[{v}.len() - {}])", after.len() - i));
                }
            }
        }
    }

    fn names_for(&mut self, ps: &[Pat]) -> Vec<String> {
        ps.iter().map(|p| if binds_any(p) { self.fresh("b") } else { "_".into() }).collect()
    }
    /// `binds` for the parts of a value, which already have these names.
    fn binds_parts(&mut self, mut parts: Vec<(&Pat, String)>, held: Held) {
        let in_box = |p: &Pat| matches!(p, Pat::Variant(_, var, _) if is_boxed(&var.fields)) && binds_any(p);
        parts.retain(|(_, n)| n != "_");
        // What the pattern leaves is dropped where it is: in the box, or in the
        // part. All of them are declared here, in order, before any name.
        let opens = held == Held::Own && parts.iter().any(|(p, _)| in_box(p));

        if opens {
            for (p, n) in &mut parts {
                if in_box(p) {
                    *n = self.open(p, n);
                } else {
                    put!(self, "let {n} = {n};\n");
                }
            }
        }

        for (p, n) in parts {
            if opens && in_box(p) {
                self.binds_box(p, held, &n);
            } else {
                self.binds(p, held, &n);
            }
        }
    }
    /// The box of a variant that is known to match.
    fn open(&mut self, p: &Pat, v: &str) -> String {
        let Pat::Variant(ty, var, _) = p else { unreachable!("only a variant has a box") };
        let b = self.fresh("b");
        put!(self, "let {}({b}) = {v} else {{ unreachable!() }};\n", self.variant_path(ty, &var.name));
        b
    }
    fn binds_box(&mut self, p: &Pat, held: Held, b: &str) {
        let Pat::Variant(ty, var, ps) = p else { unreachable!("only a variant has a box") };
        let names = self.names_for(ps);
        let parts = if held == Held::Own { format!("*{b}") } else { unboxed(held, &format!("*{b}")) };
        let payload = self.payload(ty, &var.name, &names);
        put!(self, "let {}_{}{payload} = {parts};\n", self.type_path(ty), var.name);
        self.binds_parts(ps.iter().zip(names).collect(), held);
    }

    fn variant_path(&self, ty: &Ty, v: &str) -> String {
        match ty {
            Ty::Named(n, _) if n.starts_with("Rust.") => {
                format!("{}::{}", self.type_path(ty), rust_word(v))
            }
            Ty::Named(..) => format!("{}::V_{v}", self.names[ty]),
            _ => v.to_string(),
        }
    }

    /// What a pattern has after the name of a variant.
    fn variant_parts(&self, of: &Ty, v: &Variant, names: &[String]) -> String {
        if v.record && matches!(of, Ty::Named(n, _) if n.starts_with("Rust.")) {
            let parts: Vec<String> =
                v.fields.iter().zip(names).map(|(f, n)| format!("{}: {n}, ", rust_word(&f.name))).collect();
            return format!(" {{ {}.. }}", parts.concat());
        }

        // The box of a variant is its only part.
        self.payload(of, if is_boxed(&v.fields) { "" } else { &v.name }, names)
    }

    // ------------------------------------------------------------- expressions

    /// The code before, between and after the two operands.
    fn arith(&self, op: BinOp, ty: &Ty, span: &Span, fits: bool) -> (String, &'static str, String) {
        use BinOp::*;

        let f = match op {
            Add => "add",
            Sub => "sub",
            Mul => "mul",
            Div => "div",
            Rem => "rem",
            WrapAdd => "wrap_add",
            WrapSub => "wrap_sub",
            WrapMul => "wrap_mul",
            Shl => "shl",
            WrapShl => "wrap_shl",
            Shr | Compose => "shr",
            Xor => return ("(".into(), " ^ ", ")".into()),
            And => return ("(".into(), " & ", ")".into()),
            Or => return ("(".into(), " | ", ")".into()),
            _ => unreachable!("not arithmetic: {}", op.text()),
        };

        let of = match ty.strip() {
            _ if matches!(op, Add | Sub | Mul | Div | Rem) => "Num",
            Ty::Lanes(..) => "WholeLanes",
            _ => "Int",
        };

        let of = match ty.strip() {
            t if is_duration(t) => "Length",
            _ if fits => "Fits",
            _ => of,
        };
        (format!("nz::{of}::{f}("), ", ", format!(", {})", self.at(span)))
    }

    /// The arguments of `f`. Its generic parameters are a `&T` of Rust.
    fn given(&mut self, f: &str, xs: &[Expr]) {
        let f = self.program.fns.get(f).filter(|f| !f.generics.is_empty());

        for (i, x) in xs.iter().enumerate() {
            let is_thin = f.is_some_and(|f| matches!(&f.params[i].1, Ty::Ref(t) if matches!(**t, Ty::Param(_))));

            if is_thin && is_wide(&x.ty) {
                self.thin(x);
            } else {
                self.expr(x);
            }

            put!(self, ", ");
        }
    }
    fn list(&mut self, xs: &[Expr]) {
        for x in xs {
            self.expr(x);
            put!(self, ", ");
        }
    }

    /// `text.push_str "#{n}, "` writes the parts right into the text, unless one of them
    /// leaves the function halfway, or needs the text.
    fn push_parts(&mut self, name: &str, given: &[Expr], e: &Expr) -> bool {
        let Some(parts) = pushed_parts(name, given).filter(|_| !self.copied.contains(&e.span)) else { return false };

        let start = self.out.len();
        put!(self, "{{ let text: &mut String = ");
        self.expr(&given[0]);
        put!(self, "; ");
        self.parts(parts);
        put!(self, "}}");
        self.lent.push((start..self.out.len(), e.span.clone()));
        true
    }
    /// `xs.extend (ys.map f)` adds the items one by one, unless a step needs `xs`.
    fn extend_by_steps(&mut self, name: &str, given: &[Expr], e: &Expr) -> bool {
        let steps = extended_by_steps(name, given).filter(|_| !self.copied.contains(&e.span));
        let Some(steps) = steps else { return false };
        let start = self.out.len();
        let counted = if steps.iter().all(rooms::is_counted) { "_counted" } else { "" };
        put!(self, "nz::vector_extend{counted}(");
        self.expr(&given[0]);
        put!(self, ", ");
        self.list(steps);
        put!(self, ")");
        self.lent.push((start..self.out.len(), e.span.clone()));
        true
    }
    /// A call's arguments. When the first one is borrowed mutably, the
    /// others are worked out before it: `xs.push xs.len`.
    fn call(&mut self, f: &str, xs: &[Expr], at: Option<&Span>) {
        let early = is_early(xs);
        let next = self.next_call.take();
        let note = |w: &mut Self| w.calls.extend(next.map(|(span, name)| (w.out.len(), Some(span), name)));

        if !early {
            note(self);
            put!(self, "{f}(");
            self.given(f, xs);
        } else {
            let names = self.early(Some(&xs[0]), &xs[1..]);
            note(self);
            put!(self, "{f}(");
            self.expr(&xs[0]);
            put!(self, ", {names}");
        }

        if let Some(span) = at {
            let at = self.at(span);
            put!(self, "{at}");
        }

        put!(self, "){}", if early { " }" } else { "" });
    }

    /// Opens a block with a name for each argument, and gives the names.
    /// `place` is what the call changes.
    fn early(&mut self, place: Option<&Expr>, xs: &[Expr]) -> String {
        put!(self, "{{ ");

        if let Some(place) = place {
            self.early_indices(place, xs.iter().all(is_quiet));
        }

        let names: Vec<String> = xs.iter().map(|_| self.fresh("a")).collect();

        for (x, n) in xs.iter().zip(&names) {
            self.declare_borrowed(x);
            put!(self, "let {n} = ");

            self.expr(x);
            put!(self, "; ");
        }

        names.iter().map(|x| format!("{x}, ")).collect()
    }

    /// Works out the indices of a place that is about to be changed, from left
    /// to right. Rust borrows the place only later, but an index out of bounds
    /// has to stop the program before what comes after it runs.
    fn early_indices(&mut self, place: &Expr, is_rest_quiet: bool) {
        let items = indexed(place);
        let last_loud = items.iter().rposition(|(_, index)| !is_quiet(index)).unwrap_or(0);
        let checked = if is_rest_quiet { last_loud } else { items.len() };

        for (i, (item, index)) in items.into_iter().enumerate() {
            let name = self.fresh("i");
            put!(self, "let {name} = ");
            self.expr(index);
            put!(self, "; ");
            self.made.insert(index, name);

            if i < checked && is_checkable(item) {
                put!(self, "_ = &");
                self.expr(item);
                put!(self, "; ");
            }
        }
    }

    /// What a `let` borrows lives as long as its variable (as `lasts` says in
    /// `ownership/graph.rs`). Rust does that for `let part = &xs[1..]`, but not
    /// for `let part = Some &xs[1..]`: this gives such a value a variable.
    fn declare_borrowed(&mut self, value: &Expr) {
        let mut found = Vec::new();
        find_borrowed(value, true, &mut found);

        for x in found {
            let name = self.fresh("lent_");
            // SAFETY: `x` is a part of `value`, which is still there.
            let ty = unsafe { &(*x).ty };
            let ty = if lends_wide(ty) { format!(": {}", self.ty(ty)) } else { String::new() };
            put!(self, "let mut {name}{ty};\n");
            self.unmade.insert(x, name);
        }
    }
    /// Gives the variable of the value that this is a borrow of its value.
    fn make_borrowed(&mut self, place: &Expr) -> bool {
        let of = borrowed_value(place).0;
        let Some(name) = self.unmade.remove(&std::ptr::from_ref(of)) else { return false };
        put!(self, "{{ {name} = ");
        self.behind_borrow(of, Self::expr);
        put!(self, "; ");
        self.made.insert(of, name);
        true
    }

    fn expr(&mut self, e: &Expr) {
        let start = self.out.len();

        if let Some(name) = self.made.get(&std::ptr::from_ref(e)) {
            put!(self, "{name}");
            return self.map.push((start..self.out.len(), e.span.clone()));
        }

        let makes_vector = makes_vector(e) && !self.is_constant;
        let items = if let Ty::Vector(t) = &e.ty { self.lasting_items(t).filter(|_| makes_vector) } else { None };

        if let Some(items) = &items {
            put!(self, "nz::borrows::<_, {items}>(");
        }

        self.kind(e);

        if items.is_some() {
            put!(self, ")");
        }

        self.map.push((start..self.out.len(), e.span.clone()));
    }

    /// What a `&` is in front of. If a function takes a `&Vector`, Rust looks
    /// for a Vector inside a block too, where `ty` may say `nz::Borrows`.
    fn behind_borrow(&mut self, e: &Expr, print: fn(&mut Self, &Expr)) {
        let is_block =
            matches!(e.kind, Kind::If(..) | Kind::Match(..) | Kind::Block(..) | Kind::Inline(_) | Kind::FromRust(..));
        let items = if let Ty::Vector(t) = &e.ty { self.lasting_items(t).filter(|_| is_block) } else { None };
        let items = items.filter(|_| !self.made.contains_key(&std::ptr::from_ref(e)));

        if let Some(items) = &items {
            put!(self, "nz::borrows::<_, {items}>(");
        }

        print(self, e);

        if items.is_some() {
            put!(self, ")");
        }
    }

    /// A place that is about to be changed.
    fn place_mut(&mut self, e: &Expr) {
        let indices = indexed(e);

        if indices.is_empty() {
            return self.indexed_place(e);
        }

        put!(self, "(*{{ ");
        self.early_indices(e, true);
        put!(self, "&mut ");
        self.indexed_place(e);
        put!(self, " }})");

        for (_, index) in indices {
            self.made.remove(&std::ptr::from_ref(index));
        }
    }

    fn indexed_place(&mut self, e: &Expr) {
        let start = self.out.len();

        match &e.kind {
            Kind::Index(b, i) => {
                let n = self.made[&std::ptr::from_ref(&**i)].clone();

                if let Some(f) = self.program.index_places.get(&b.ty) {
                    put!(self, "(*unsafe {{ nz::item_mut(&mut ");
                    self.indexed_place(b);
                    let at = self.at(&e.span);
                    put!(self, ", {n}, {f}, {at}) }})");
                    return;
                }

                let of = match b.ty == Ty::hidden() {
                    true => "rust_at_mut",
                    _ if is_inside(i) => "inside_mut",
                    _ => "at_mut",
                };
                put!(self, "(*nz::{of}(&mut ");
                self.indexed_place(b);
                let at = self.at(&i.span);
                put!(self, ", {n}, {at}))");
            }
            Kind::Field(b, n) => {
                let f = self.field_path(&b.ty, n);
                put!(self, "(");
                self.indexed_place(b);
                put!(self, ".{f})");
            }
            Kind::Deref(b) => {
                put!(self, "(*");
                self.indexed_place(b);
                put!(self, ")");
            }
            _ => return self.expr(e),
        }

        self.map.push((start..self.out.len(), e.span.clone()));
    }

    /// A future as itself, without a box around it, if it is made here.
    fn future(&mut self, e: &Expr) {
        match &e.kind {
            Kind::Call(f, xs) if self.async_calls.contains_key(f.as_str()) => {
                // It holds itself, so it needs a box after all.
                let is_inside_itself = self.leads_to(f, self.current);
                put!(self, "{}", if is_inside_itself { "nz::fut(" } else { "" });

                self.call(f, xs, None);
                put!(self, "{}", if is_inside_itself { ")" } else { "" });
            }
            Kind::Std(name, xs) => {
                let both = match (*name, &e.ty) {
                    ("join" | "try_join", Ty::Future(t)) => {
                        if let Ty::Result(t, _) = &**t {
                            t
                        } else {
                            t
                        }
                    }
                    _ => &e.ty,
                };
                let rust = match both {
                    Ty::Tuple(ts) if self.is_last_first(ts) => "::<nz::Tuple2<_, _>, _, _",
                    Ty::Tuple(_) => "::<(_, _), _, _",
                    _ => "",
                };
                let end = if rust.is_empty() {
                    ""
                } else if *name == "join" {
                    ">"
                } else {
                    ", _>"
                };
                put!(self, "nz::{}{rust}{end}(", name.replace('.', "_"));
                self.futures(xs);
                put!(self, ")");
            }
            Kind::Keeping(values, x) => {
                put!(self, "{{ ");

                for (name, value) in values {
                    put!(self, "let {name} = ");

                    if is_part(value) {
                        self.lend_whole(value);
                    } else {
                        self.expr(value);
                    }

                    put!(self, "; ");
                }

                if self.makes_future(x) {
                    put!(self, "async move {{ (");
                    self.future(x);
                    put!(self, ").await }} }}");
                } else {
                    // The function runs now, and only its future later.
                    put!(self, "nz::started(async move {{ let work = ");
                    self.expr(x);
                    put!(self, "; nz::later().await; work.await }}) }}");
                }
            }
            Kind::Scope(name, body) => {
                let Ty::Future(result) = &e.ty else { unreachable!() };
                let error = if let Ty::Result(_, e) = &**result { self.ty(e) } else { "()".into() };
                let (result, end) = (self.ty(result), if error == "()" { "end" } else { "end_fallible" });
                put!(
                    self,
                    "async {{ let mut {name}: nz::Tasks<'_, {error}> = nz::Tasks::new(); let limits = {name}.limits(); "
                );
                put!(self, "let result: {result} = nz::under(limits, async {{ ");
                let (loops, inline) = (std::mem::take(&mut self.loops), self.inline.take());
                self.expr(body);
                (self.loops, self.inline) = (loops, inline);
                put!(self, " }}).await; {name}.{end}(result).await }}");
            }
            _ => self.expr(e),
        }
    }
    fn futures(&mut self, xs: &[Expr]) {
        for x in xs {
            if matches!(x.ty, Ty::Future(_)) {
                self.future(x);
            } else {
                self.expr(x);
            }

            put!(self, ", ");
        }
    }
    /// Can a call of the `async` function `from` await one of `to`?
    fn leads_to(&self, from: &str, to: &str) -> bool {
        let (mut left, mut seen) = (vec![from], HashSet::new());

        while let Some(name) = left.pop() {
            if name == to {
                return true;
            }

            if seen.insert(name) {
                left.extend(self.async_calls.get(name).into_iter().flatten().map(|n| n.as_str()));
            }
        }

        false
    }
    fn makes_future(&self, e: &Expr) -> bool {
        matches!(e.ty, Ty::Future(_))
            && match &e.kind {
                Kind::Call(f, _) => self.async_calls.contains_key(f.as_str()),
                Kind::Std(..) | Kind::Keeping(..) | Kind::Scope(..) => true,
                _ => false,
            }
    }

    /// `&p` of a String or a Vector.
    fn lend_whole(&mut self, p: &Expr) {
        if let Some(borrow) = behind_wide(p) {
            if !matches!(borrow.kind, Kind::Local(_)) {
                return self.expr(borrow);
            }

            // A closure then only takes the borrow along, and none of the variable.
            put!(self, "nz::{}(&*", if is_text(&p.ty) { "Str" } else { "List" });
            self.expr(borrow);
            return put!(self, ".0)");
        }

        if is_part(p) {
            return self.kind(p);
        }

        if let Some(text) = bytes_of(p) {
            self.expr(text);
            return put!(self, ".bytes()");
        }

        let is_made = self.make_borrowed(p);
        // A field of a Rust value stays what it is.
        let is_rust =
            matches!(&p.kind, Kind::Field(x, _) if matches!(x.ty.strip(), Ty::Named(n, _) if n.starts_with("Rust.")));
        put!(self, "{}(&", if is_rust { "" } else { "nz::lend" });
        self.behind_borrow(p, Self::expr);
        put!(self, "){}", if is_made { " }" } else { "" });
    }
    /// The items of a Vector, as Rust's own slice.
    fn items(&mut self, vector: &Expr) {
        if behind_wide(vector).is_some() || bytes_of(vector).is_some() || is_part(vector) {
            put!(self, "(");
            self.lend_whole(vector);
            return put!(self, ".0)");
        }

        put!(self, "&");
        self.expr(vector);
    }
    /// A borrow for generic code, which takes a `&T`.
    fn thin(&mut self, x: &Expr) {
        match &x.kind {
            Kind::Ref(p)
                if behind_wide(p).is_none()
                    && bytes_of(p).is_none()
                    && !is_part(p)
                    && !matches!(p.kind, Kind::Rust(..) | Kind::FromRust(..)) =>
            {
                put!(self, "&");
                self.behind_borrow(p, Self::expr);
            }
            _ => {
                put!(self, "&*");
                self.expr(x);
                put!(self, ".whole()");
            }
        }
    }

    fn kind(&mut self, e: &Expr) {
        if self.makes_future(e) {
            put!(self, "nz::fut(");
            self.future(e);
            return put!(self, ")");
        }

        match &e.kind {
            Kind::Await(x) => {
                put!(self, "(");
                self.future(x);
                put!(self, ").");

                if let Kind::Call(f, _) = &x.kind {
                    let call = self.called(f, &x.span);
                    self.calls.extend(call.map(|(span, name)| (self.out.len(), Some(span), name)));
                }

                put!(self, "await");
            }
            Kind::Scope(..) | Kind::Keeping(..) => unreachable!("a future"),
            Kind::Unit => put!(self, "()"),
            Kind::Bool(b) => put!(self, "{b}"),
            Kind::Int(n) => {
                let ty = self.ty(&e.ty);

                if n.is_negative() {
                    put!(self, "({n}_{ty})")
                } else {
                    put!(self, "{n}_{ty}")
                }
            }
            Kind::Float(f) => {
                let ty = self.ty(&e.ty);
                put!(self, "({f:?}_f64 as {ty})")
            }
            Kind::Char(c) => put!(self, "{c:?}"),
            Kind::Str(s) => put!(self, "nz::text({s:?})"),
            Kind::Local(n) if self.behind.contains(n) => put!(self, "(*{n})"),
            Kind::Local(n) => put!(self, "{n}"),
            // A borrow has no such field, only where the items are and how many.
            Kind::Field(b, n) if n == "count" && behind_wide(b).is_some() => {
                self.items(b);
                put!(self, ".len()");
            }
            Kind::Field(b, n) => {
                let f = self.field_path(&b.ty, n);
                put!(self, "(");
                self.expr(b);
                put!(self, ".{f}{})", start_as_ptr(&b.ty, n));
            }
            Kind::Index(b, i) => {
                if let Some(f) = self.program.index_places.get(&b.ty) {
                    put!(self, "(*unsafe {{ nz::item(&");
                    self.expr(b);
                    put!(self, ", ");
                    self.expr(i);
                    let at = self.at(&e.span);
                    put!(self, ", {f}, {at}) }})");
                    return;
                }

                put!(self, "(*nz::{}(", if is_inside(i) { "inside" } else { "at" });

                self.items(b);

                put!(self, ", ");
                self.expr(i);
                let at = self.at(&i.span);
                put!(self, ", {at}))");
            }
            Kind::Deref(b) => {
                put!(self, "(*");
                self.expr(b);
                put!(self, "{})", if is_wide(&b.ty) { ".whole()" } else { "" });
            }
            Kind::Copy(p) | Kind::Move(p) => self.expr(p),
            // The text of a literal is never freed, so a borrow of it can last.
            Kind::Ref(p) if matches!(p.kind, Kind::Str(_)) => {
                let Kind::Str(s) = &p.kind else { unreachable!() };
                put!(self, "nz::Str({s:?})");
            }
            Kind::Ref(p) if matches!(p.ty, Ty::Stored(_)) && matches!(e.ty.strip(), Ty::Fn(..)) => {
                put!(self, "(");
                self.expr(p);
                put!(self, ").0.as_ref()");
            }
            Kind::Ref(p) if self.lend_from_rust(p) => {}
            Kind::Ref(p) if is_wide(&e.ty) => self.lend_whole(p),
            Kind::Ref(p) => {
                let is_made = self.make_borrowed(p);
                put!(self, "(&");
                self.behind_borrow(p, Self::expr);
                put!(self, "){}", if is_made { " }" } else { "" });
            }
            Kind::RefMut(p) => {
                let is_made = self.make_borrowed(p);
                put!(self, "(&mut ");
                self.behind_borrow(p, Self::place_mut);
                put!(self, "){}", if is_made { " }" } else { "" });
            }
            Kind::Arith(op, a, b, fits) => {
                let (before, between, after) = self.arith(*op, &e.ty, &e.span, *fits);
                put!(self, "{before}");
                self.expr(a);
                put!(self, "{between}");
                self.expr(b);
                put!(self, "{after}");
            }
            Kind::Compare(op, a, b) => {
                let (before, between, after) = self.comparison(*op, [&a.ty, &b.ty], &e.span);
                put!(self, "{before}");
                self.expr(a);
                put!(self, "{between}");
                self.expr(b);
                put!(self, "{after}");
            }
            Kind::And(a, b) | Kind::Or(a, b) => {
                let sign = if matches!(e.kind, Kind::And(..)) { "&" } else { "|" };
                put!(self, "(");
                self.expr(a);
                put!(self, " {} ", sign.repeat(if is_quick_test(b) { 1 } else { 2 }));
                self.expr(b);
                put!(self, ")");
            }
            Kind::Not(a) => {
                put!(self, "(!");
                self.expr(a);
                put!(self, ")");
            }
            Kind::Neg(a) => {
                put!(self, "nz::Num::neg(");
                self.expr(a);
                let at = self.at(&e.span);
                put!(self, ", {at})");
            }
            Kind::Call(f, xs) if self.push_parts(f, xs, e) || self.extend_by_steps(f, xs, e) => {}
            Kind::Call(f, xs) if self.push_with_room(f, xs) => {}
            Kind::Call(f, xs) => {
                self.next_call = self.called(f, &e.span);

                // Only a Vector itself knows this.
                if let ("vector_capacity", [Expr { kind: Kind::Ref(p), .. }]) = (f.as_str(), &xs[..]) {
                    if behind_wide(p).is_none() && bytes_of(p).is_none() {
                        put!(self, "(");
                        self.expr(p);
                        return put!(self, ".f_block.f_size)");
                    }
                }

                self.call(f, xs, self.program.refusing.contains(f).then_some(&e.span));
            }
            Kind::CallValue(f, xs) => {
                let early = if is_late(f, xs) { Some(self.early(None, xs)) } else { None };
                put!(self, "(");
                self.expr(f);
                put!(self, ")(");

                match &early {
                    Some(names) => put!(self, "{names}) }}"),
                    None => {
                        self.list(xs);
                        put!(self, ")");
                    }
                }
            }
            // The Vector is only there for the ownership check.
            Kind::Std("index.first", xs) => self.expr(&xs[1]),
            Kind::Std(n, xs) => self.std(n, xs, e),
            Kind::Limit(n) => match &e.ty {
                Ty::Float(t) if *n == "PI" => put!(self, "std::{t}::consts::{n}"),
                t => {
                    let ty = self.ty(t);
                    put!(self, "{ty}::{n}")
                }
            },
            Kind::Ordering(o) => put!(self, "std::sync::atomic::Ordering::{o}"),
            Kind::Closure { params, body, moves } => {
                let Ty::Fn(types, ret) = &e.ty else { unreachable!() };
                let closures = self.closures;
                let returned = params.iter().find_map(|(n, _)| closures.returned.get(n));
                let is_kept = params.iter().any(|(n, _)| closures.kept.contains(n));
                let lends = returned.filter(|_| !is_kept);

                if let Some(&changes) = lends {
                    let of = self.lending_call(if changes { "FnMut" } else { "Fn" }, types, ret);
                    let names: Vec<_> = self.generics.iter().map(|g| g.split(':').next().unwrap()).collect();
                    let names: String = names.iter().map(|n| format!("{n}, ")).collect();
                    let generics: String = self.generics.iter().map(|g| format!("{g}, ")).collect();
                    put!(self, "{{ fn lends<{generics}F: {of}>(f: F) -> F {{ f }} lends::<{names}_>");
                }

                put!(self, "({}|", if *moves { "move " } else { "" });

                for (n, t) in params {
                    // Rust would take every borrow, and so let none stay.
                    let ty = if closures.kept.contains(n) { "_".into() } else { self.ty(t) };
                    put!(self, "mut {n}: {ty}, ");
                }

                let ret = self.ty(ret);
                let is_lending = closures.lending.contains(&e.span);
                put!(self, "| -> {ret} {{ {}", if is_lending { "nz::unbound(" } else { "" });

                for (n, t) in params.iter().filter(|p| closures.kept.contains(&p.0)) {
                    let ty = self.ty(t);
                    put!(self, "let mut {n}: {ty} = {n}; ");
                }

                let inline = self.inline.take();
                self.expr(body);
                self.inline = inline;
                put!(self, " {}}})", if is_lending { ")" } else { "" });

                if lends.is_some() {
                    put!(self, " }}");
                }
            }
            Kind::Tuple(xs) => {
                let Ty::Tuple(ts) = &e.ty else { unreachable!("the type of a tuple") };

                if !self.is_last_first(ts) {
                    put!(self, "(");
                    self.list(xs);
                    return put!(self, ")");
                }

                put!(self, "nz::Tuple{} {{ ", xs.len());

                for (i, x) in xs.iter().enumerate() {
                    put!(self, "p{i}: ");
                    self.expr(x);
                    put!(self, ", ");
                }

                put!(self, "}}");
            }
            Kind::Vector(xs) if self.is_constant => {
                put!(self, "nz::constant(const {{ &[");
                self.list(xs);
                put!(self, "] }})");
            }
            Kind::Vector(xs) => {
                let Ty::Vector(t) = &e.ty else { return put!(self, "()") };

                if xs.is_empty() {
                    let ty = self.ty(t);
                    put!(self, "nz::vector::<{ty}, 0>([])");
                } else {
                    put!(self, "nz::vector([");
                    self.list(xs);
                    put!(self, "])");
                }
            }
            Kind::Range(a, b, inclusive) => {
                put!(self, "nz::Range::new(");
                self.expr(a);
                put!(self, ", ");
                self.expr(b);
                let at = self.at(&e.span);
                put!(self, ", {inclusive}, {at})");
            }
            Kind::Struct(fields) => {
                let name = self.names[&e.ty].clone();
                let boxed = self.has_box(&e.ty);

                if boxed {
                    put!(self, "{name} {{ parts: Box::new({name}_parts {{ ");
                } else {
                    put!(self, "{name} {{ ");
                }

                for (n, x) in fields {
                    put!(self, "f_{n}: ");

                    if nonzero(&e.ty) {
                        put!(self, "std::num::NonZeroU32::new(");
                        self.expr(x);
                        put!(self, ").unwrap()");
                    } else if is_start(&e.ty, n) {
                        put!(self, "nz::start_of(");
                        self.expr(x);
                        put!(self, ")");
                    } else {
                        self.expr(x);
                    }

                    if n == "entries" && matches!(&e.ty, Ty::Named(n, _) if n == crate::link::CORE_MAP) {
                        put!(self, ".into()");
                    }

                    put!(self, ", ");
                }

                if !generics(&e.ty).is_empty() {
                    put!(self, "items: std::marker::PhantomData ");
                }

                put!(self, "}}{}", if boxed { ") }" } else { "" });
            }
            Kind::Variant(v, xs) => {
                match &e.ty {
                    Ty::Named(..) => {
                        let path = self.variant_path(&e.ty, v);
                        put!(self, "{path}");
                    }
                    t => {
                        // `Ok::<T, E>`: the other type may not be visible.
                        let ty = self.ty(t);
                        put!(self, "<{ty}>::{v}");
                    }
                }

                if !xs.is_empty() {
                    let boxed = is_boxed(self.fields_of(&e.ty, Some(v)));

                    if boxed {
                        put!(self, "(Box::new({}_{v}", self.names[&e.ty]);
                    }

                    let is_reversed = self.is_reversed(&e.ty, v);
                    put!(self, "{}", if is_reversed { " { " } else { "(" });

                    for (i, x) in xs.iter().enumerate() {
                        if is_reversed {
                            put!(self, "p{i}: ");
                        }

                        self.expr(x);
                        put!(self, ", ");
                    }

                    put!(self, "{}{}", if is_reversed { "}" } else { ")" }, if boxed { "))" } else { "" });
                }
            }
            Kind::Update(base, fields) => {
                put!(self, "{{ let mut base = ");
                self.expr(base);
                put!(self, "; ");

                for (n, x) in fields {
                    put!(self, "let u_{n} = ");
                    self.expr(x);
                    put!(self, "; ");
                }

                for (n, _) in fields {
                    put!(self, "base.{} = u_{n}; ", self.field_path(&e.ty, n));
                }

                put!(self, "base }}");
            }
            Kind::Format(parts) => {
                put!(self, "{{ let mut whole = string_with_capacity(");
                self.room(parts);
                put!(self, "); let text = &mut whole; ");
                self.parts(parts);
                put!(self, "whole }}");
            }
            Kind::If(c, t, f) => {
                put!(self, "(if ");
                self.expr(c);
                put!(self, " {{ ");
                self.expr(t);
                put!(self, " }}");

                if let Some(f) = f {
                    put!(self, " else {{ ");
                    self.expr(f);
                    put!(self, " }}");
                }

                put!(self, ")");
            }
            Kind::Match(subject, arms) => {
                let label = self.fresh("'m");
                let v = self.fresh("on_");
                put!(self, "{label}: {{ ");
                self.declare_borrowed(subject);
                put!(self, "let mut {v} = ");
                let is_lent = !arms.iter().any(|a| binds_any(&a.pat)) && self.lend_from_rust(subject);

                if !is_lent {
                    self.expr(subject);
                }

                put!(self, ";\n");
                let ty = if is_lent { Ty::Ref(Box::new(subject.ty.clone())) } else { subject.ty.clone() };
                let (held, look) = held(&ty, &v);
                // Rust's `match` finds the arm, in one jump if it can. The names
                // come after that, because a guard may still borrow the value.
                put!(self, "match {look} {{\n");

                for arm in arms {
                    let (pat, says_all) = self.rust_pat(&arm.pat);
                    put!(self, "{pat}");

                    if !says_all {
                        let test = self.test(&arm.pat, &look);
                        put!(self, " if {test}");
                    }

                    if let Some((pat, guard)) = &arm.guard {
                        let r = self.fresh("on_");
                        put!(self, " {} {{\nlet {r} = {look};\n", if says_all { "if" } else { "&&" });
                        self.binds(pat, Held::Ref, &r);
                        self.expr(guard);
                        put!(self, "\n}}");
                    }

                    put!(self, " => {{\n");
                    self.binds(&arm.pat, held, &v);
                    put!(self, "break {label} ");
                    self.expr(&arm.body);
                    put!(self, ";\n}}\n");
                }

                put!(self, "_ => unreachable!()\n}} }}");
            }
            Kind::Block(stmts, last) => self.block(stmts, last.as_deref()),
            Kind::Return(x) => {
                match &self.inline {
                    Some(label) => put!(self, "break {label} "),
                    None => put!(self, "return "),
                }

                self.expr(x);
            }
            Kind::Inline(body) => {
                let label = self.fresh("'fun_");
                let outer = self.inline.replace(label.clone());
                put!(self, "{label}: {{ ");
                self.expr(body);
                put!(self, " }}");
                self.inline = outer;
            }
            Kind::Break => put!(self, "break {}", self.loops.last().expect("a loop around `break`")),
            Kind::Continue => put!(self, "continue {}", self.loops.last().expect("a loop around `continue`")),
            Kind::Rust(f, xs) => {
                let start = self.out.len();
                self.rust_call(f, xs, false, &e.span);
                self.rust_calls.push((start..self.out.len(), e.span.clone()));
            }
            Kind::FromRust(t, x) => self.converted(x, |s, v| s.take(v, t)),
            Kind::InRust { name, ty, place, body } => {
                // A `match` keeps a lock's guard until the end.
                put!(self, "match ");
                self.expr(place);
                let copy = self.take(&format!("::std::mem::take({name}_at)"), ty);
                let back = self.give("x", ty);
                put!(self, " {{ {name}_at => {{ let {name}_in = {copy}; ");
                put!(self, "let mut {name}_in = nz::PutBack::new({name}_in, {name}_at, |x| {back}); ");
                put!(self, "let {name} = {name}_in.value(); let r = ");
                self.behind.insert(name.clone());
                self.expr(body);
                put!(self, "; r }} }}");
            }
            Kind::Each(item, x) => {
                self.expr(x);
                let v = self.fresh("r");
                let x = self.take(&v, item);
                put!(self, ".map(|{v}| {x})");
            }
            Kind::Dyn(x) => {
                put!(self, "(");
                self.expr(x);
                put!(self, " as {})", self.ty(&e.ty));
            }
            Kind::Dispatch(name, params) => put!(self, "{}.m_{name}({})", params[0], params[1..].join(", ")),
            Kind::Todo => {
                let at = self.at(&e.span);
                put!(self, "nz::trap(\"this isn't written yet\", {at})");
            }
        }
    }

    /// What stands around the two sides of a comparison, which are borrows.
    fn comparison(&mut self, op: BinOp, [of, with]: [&Ty; 2], span: &Span) -> (String, String, String) {
        if of.strip() != with.strip() && matches!(op, BinOp::Eq | BinOp::Ne) {
            let not = if op == BinOp::Ne { "!" } else { "" };
            return (format!("({not}nz::alike("), ", ".into(), format!(", |a, b| {}))", self.alike(of, with)));
        }

        let is_float = matches!(of.strip(), Ty::Float(_));

        let test = match op {
            BinOp::Lt if is_float => "is_lt",
            BinOp::Le if is_float => "is_le",
            BinOp::Gt if is_float => "is_gt",
            BinOp::Ge if is_float => "is_ge",
            _ if is_wide(of) => return ("(".into(), format!(" {} ", op.text()), ")".into()),
            _ => return ("(*".into(), format!(" {} *", op.text()), ")".into()),
        };

        let at = self.at(span);
        ("(nz::order(*".into(), ", *".into(), format!(", {at}).{test}())"))
    }

    /// Are `a` and `b` the same? They are borrows, and one of them has borrows in it where the
    /// other one has values: `["a", "b"] == text.words`.
    fn alike(&self, of: &Ty, with: &Ty) -> String {
        // From a borrow of what is inside to a borrow of the value itself.
        let part = |name: &str, t: &Ty| match t {
            Ty::Ref(_) | Ty::RefMut(_) if !lends_wide(t.strip()) => format!("&**{name}"),
            _ if lends_wide(t.strip()) => format!("nz::lend({name})"),
            _ => name.to_string(),
        };
        let inside = |s: &Self, a: &Ty, b: &Ty| {
            format!("{{ let (a, b) = ({}, {}); {} }}", part("a", a), part("b", b), s.alike(a, b))
        };

        match (of.strip(), with.strip()) {
            (a, b) if a == b => "a == b".to_string(),
            (Ty::Vector(a), Ty::Vector(b)) => {
                format!("a.len() == b.len() && a.iter().zip(b.iter()).all(|(a, b)| {})", inside(self, a, b))
            }
            (Ty::Option(a), Ty::Option(b)) => {
                format!(
                    "match (a, b) {{ (Some(a), Some(b)) => {}, (None, None) => true, _ => false }}",
                    inside(self, a, b)
                )
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                let same = |i: usize| {
                    let [x, y] = [of, with].map(|t| self.field_path(t, &i.to_string()));
                    format!("({{ let (a, b) = (&a.{x}, &b.{y}); {} }})", inside(self, &xs[i], &ys[i]))
                };
                (0..xs.len().min(ys.len())).map(same).collect::<Vec<_>>().join(" && ")
            }
            _ => "a == b".to_string(),
        }
    }

    fn assert(&mut self, what: &Expr) {
        let words: Vec<&str> = self.sources.text(&what.span).split_whitespace().collect();
        let (words, at) = (words.join(" "), self.at(&what.span));
        let text = without_parens(&words);
        let Kind::Compare(op, a, b) = &what.kind else {
            put!(self, "if !");
            self.expr(what);
            put!(self, " {{ nz::not_true({text:?}, None, {at}) }}");
            return;
        };
        let and = if is_wide(&a.ty) { "&" } else { "" };
        put!(self, "match ({and}");
        self.expr(a);
        put!(self, ", {and}");
        self.expr(b);
        let (before, between, after) = self.comparison(*op, [&a.ty, &b.ty], &what.span);
        put!(self, ") {{ (left, right) => if !{before}left{between}right{after} ");
        put!(self, "{{ nz::not_true({text:?}, Some([left, right]), {at}) }} }}");
    }

    /// Is it a struct that is a box with its fields?
    fn has_box(&self, ty: &Ty) -> bool {
        is_boxed(self.fields_of(ty.strip(), None))
    }
    /// The way to a field from a value of this type.
    fn field_path(&self, of: &Ty, name: &str) -> String {
        match of.strip() {
            Ty::Tuple(ts) if self.is_last_first(ts) => format!("p{name}"),
            Ty::Tuple(_) => name.to_string(),
            _ if self.has_box(of) => format!("parts.{}", field_name(of, name)),
            _ => field_name(of, name),
        }
    }
    fn fields_of(&self, ty: &Ty, variant: Option<&str>) -> &'a [Field] {
        match self.types.get(ty).map(|t| &t.kind) {
            Some(TypeKind::Struct(fs)) => fs,
            Some(TypeKind::Enum(vs)) => {
                vs.iter().find(|v| Some(v.name.as_str()) == variant).map(|v| v.fields.as_slice()).unwrap_or_default()
            }
            None => &[],
        }
    }

    /// How many bytes a text needs. It is a guess for most values: too low a one
    /// makes the text grow, and too high a one wastes memory in every short text.
    fn room(&mut self, parts: &[Part]) {
        let mut known = 0;

        for part in parts {
            known += match part {
                Part::Text(s) => s.len(),
                Part::Hole(x, None) => match x.ty.strip() {
                    Ty::Str if is_variable(x) => {
                        put!(self, "string_len(");
                        self.expr(x);
                        put!(self, ") + ");
                        0
                    }
                    Ty::Int("u8" | "i8") => 4,
                    Ty::Int("u16" | "i16") => 6,
                    // Most numbers of 64 bits are as short as those of 32.
                    Ty::Int(_) => 10,
                    Ty::Bool => 5,
                    Ty::Char => 4,
                    _ => 16,
                },
                Part::Hole(_, Some(_)) => 16,
            };
        }

        put!(self, "{known}");
    }

    fn parts(&mut self, parts: &[Part]) {
        for p in parts {
            match p {
                Part::Text(s) => put!(self, "text.push_str({s:?}); "),
                Part::Hole(x, spec) => {
                    // A `match` keeps what `v` is a part of until its end, such
                    // as the guard of a lock.
                    put!(self, "match {}", if is_wide(&x.ty) { "&" } else { "" });
                    self.expr(x);
                    let show = |out: &str, debug: bool| {
                        format!("nz::Show::{}(v, {out})", if debug { "debug" } else { "display" })
                    };
                    let Some(spec) = spec else {
                        put!(self, " {{ v => {} }} ", show("text", false));
                        continue;
                    };
                    let s = parse_spec(spec).expect("checked while lowering");
                    let numeric = matches!(x.ty.strip(), Ty::Int(_) | Ty::Float(_));
                    let align = s.align.unwrap_or(if numeric { '>' } else { '<' });

                    let body = match (s.kind, s.precision) {
                        (Some('?'), _) => show("out", true),
                        (Some(kind), _) => format!("out.push_str(&format!(\"{{:{kind}}}\", *v))"),
                        (None, Some(p)) => format!("out.push_str(&format!(\"{{:.{p}}}\", *v))"),
                        _ => show("out", false),
                    };

                    put!(self, " {{ v => nz::pad(text, {align:?}, {}, |out| {body}) }} ", s.width);
                }
            }
        }
    }

    fn std(&mut self, n: &str, xs: &[Expr], e: &Expr) {
        match n {
            "refuse" => {
                put!(self, "nz::trap(&");
                self.expr(&xs[0]);
                put!(self, ", at)");
            }
            "test.record" => {
                put!(self, "nz::test_record(");
                self.expr(&xs[0]);
                put!(self, ", ");
                self.expr(&xs[1]);
                put!(self, ", at)");
            }
            "string.write" => {
                let Kind::Ref(arg) = &xs[1].kind else { unreachable!() };
                let Kind::Format(parts) = &arg.kind else { unreachable!() };
                put!(self, "{{ ");
                let is_quiet = parts.iter().all(|p| !matches!(p, Part::Hole(x, _) if !is_quiet(x)));
                self.early_indices(&xs[0], is_quiet);

                for p in parts {
                    if let Part::Hole(x, _) = p {
                        let name = self.fresh("value");
                        put!(self, "let {name} = *");
                        self.expr(x);
                        put!(self, "; ");
                        self.made.insert(x, format!("&{name}"));
                    }
                }

                put!(self, "let list = ");
                self.expr(&xs[0]);

                if *xs[0].ty.strip() == Ty::Str {
                    put!(self, "; let text = &mut *list; ");
                    self.parts(parts);
                    put!(self, "}}");
                } else {
                    put!(self, "; let text = &mut list.f_text; ");
                    self.parts(parts);
                    put!(self, "list }}");
                }
            }
            // A text of one character, in a place of its own for as long as the call takes.
            "char.as_text" => {
                put!(self, "*nz::lend_text((");
                self.expr(&xs[0]);
                put!(self, ").encode_utf8(&mut [0; 4]))");
            }
            "function.store" => {
                let ty = self.ty(&e.ty);
                put!(self, "{{ let f: {ty} = nz::Stored(Box::new(");
                self.expr(&xs[0]);
                put!(self, ")); f }}");
            }
            _ if n.starts_with("tasks.") => {
                put!(self, "nz::{}(", n.replace('.', "_"));
                self.futures(xs);
                put!(self, ")");
            }
            "print"
                if *xs[0].ty.strip() == Ty::Str
                    && !matches!(&xs[0].kind, Kind::Ref(x) if matches!(x.kind, Kind::Format(_))) =>
            {
                put!(self, "nz::print_text(&");
                self.expr(&xs[0]);
                put!(self, ")");
            }
            "print" | "eprint" | "log" => {
                put!(self, "{{ let mut whole = nz::line(); let text = &mut whole; ");

                match &xs[0].kind {
                    Kind::Ref(x) if matches!(x.kind, Kind::Format(_)) => {
                        let Kind::Format(parts) = &x.kind else { unreachable!() };
                        self.parts(parts);
                    }
                    _ => {
                        put!(self, "nz::Show::display({}", if is_wide(&xs[0].ty) { "&" } else { "" });
                        self.expr(&xs[0]);
                        put!(self, ", text); ");
                    }
                }

                put!(self, "nz::{n}(whole) }}");
            }
            "assert" => self.assert(&xs[0]),
            "default" => {
                let ty = self.ty(&e.ty);
                put!(self, "nz::default::<{ty}>()");
            }
            "float.from" => {
                let ty = self.ty(&e.ty);
                put!(self, "nz::Number::to_{ty}(");
                self.expr(&xs[0]);
                put!(self, ")");
            }
            // What the `iter` of a SortedMap or a Set gives.
            "steps.entries" if matches!(xs[0].kind, Kind::Std(..)) => self.expr(&xs[0]),
            "steps.entries" => {
                self.method(&xs[0], if matches!(xs[0].ty, Ty::Ref(_)) { ".iter()" } else { ".into_iter()" });

                if let (Ty::Ref(map), Ty::Vector(entry)) = (&xs[0].ty, &e.ty) {
                    let (Ty::Map(k, v), Ty::Tuple(seen)) = (&**map, &**entry) else { unreachable!("a Map") };
                    let [key, value] = [(k, "e.0", 0), (v, "e.1", 1)].map(|(own, part, i)| {
                        if seen[i] == **own {
                            format!("*{part}")
                        } else {
                            part.into()
                        }
                    });
                    put!(self, ".map(|e| ({key}, {value}))");
                }
            }
            "steps.keys" => self.method(&xs[0], ".map(|e| e.0)"),
            "steps.values" => self.method(&xs[0], ".map(|e| e.1)"),
            // They are read from the text, unless a change of it is in the way.
            "string.each_char" => {
                let start = self.out.len();

                if self.copied.contains(&e.span) {
                    self.call("string_chars", xs, None);
                    return put!(self, ".into_iter()");
                }

                self.call("nz::string_each_char", xs, None);
                self.lent.push((start..self.out.len(), e.span.clone()));
            }
            crate::constants::LENT => {
                let Kind::Vector(items) = &xs[0].kind else { unreachable!() };
                put!(self, "nz::List(const {{ &[");
                self.is_constant = true;
                self.list(items);
                self.is_constant = false;
                put!(self, "] }})");
            }
            crate::constants::COPIED => {
                let Kind::Ref(item) = &xs[0].kind else { unreachable!() };
                put!(self, "nz::constant_item(&");
                self.expr(item);
                put!(self, ")");
            }
            "clone" if is_wide(&xs[0].ty) => self.method(&xs[0], ".own()"),
            "cmp" | "hash" if is_wide(&xs[0].ty) => {
                put!(self, "nz::{n}(");

                for x in xs {
                    put!(self, "{}", if is_wide(&x.ty) { "&" } else { "" });
                    self.expr(x);
                    put!(self, ", ");
                }

                put!(self, ")");
            }
            "steps.filter" | "steps.take_while" | "steps.skip_while" | "items.find" | "items.position"
            | "items.partition" | "items.max_by" | "items.min_by" | "items.max_with" | "items.min_with"
            | "vector.sort_by"
                if takes_wide(&xs[1]) =>
            {
                let (before, after) = if n == "items.partition" { self.two_vectors(&e.ty) } else { Default::default() };
                put!(self, "{before}nz::{}(", n.replace('.', "_"));
                self.expr(&xs[0]);
                put!(self, ", nz::by_lend{}(", if n.ends_with("_with") { "_2" } else { "" });
                self.expr(&xs[1]);
                put!(self, ")){after}");
            }
            "vector.sort" | "vector.sort_with" => {
                let has_borrows = matches!(xs[0].ty.strip(), Ty::Vector(t) if self.program.holds(t));
                put!(self, "nz::{}(", n.replace('.', "_"));
                self.expr(&xs[0]);

                if let Some(order) = xs.get(1) {
                    let (before, after) = if takes_wide(order) { ("nz::by_lend_2(", ")") } else { ("", "") };
                    put!(self, ", {before}");
                    self.expr(order);
                    put!(self, "{after}");
                }

                put!(self, ", {has_borrows})");
            }
            "items.contains" if is_wide(&xs[1].ty) => {
                put!(self, "match (");
                self.expr(&xs[0]);
                put!(self, ", ");
                self.expr(&xs[1]);
                put!(self, ") {{ (items, x) => nz::items_any(items, |item| nz::lend(&item) == x) }}");
            }
            "index.inside" => self.expr(&xs[0]),
            "sum.add_all" => {
                put!(self, "nz::add_all(");
                self.expr(&xs[0]);
                put!(self, ", ");

                if let Kind::Range(a, b, inclusive) = &xs[1].kind {
                    put!(self, "nz::SumRange::new(");
                    self.expr(a);
                    put!(self, ", ");
                    self.expr(b);
                    put!(self, ", {inclusive})");
                } else {
                    self.method(&xs[1], ".0");
                }

                put!(self, ", ");
                self.expr(&xs[2]);
                put!(self, ", ");
                self.expr(&xs[3]);
                let at = self.at(&e.span);
                put!(self, ", {at})");
            }
            "items.change_all" => {
                put!(self, "nz::change_all(");
                self.method(&xs[0], ".iter_mut()");

                for x in &xs[1..4] {
                    put!(self, ", ");
                    self.expr(x);
                }

                put!(self, ", &[");
                self.list(&xs[4..]);
                let at = self.at(&e.span);
                put!(self, "], {at})");
            }
            "items.count" if let Some((bytes, test)) = filtered_bytes(&xs[0]) => {
                put!(self, "nz::items_count_bytes(");
                self.method(bytes, ".iter()");
                put!(self, ", ");
                self.expr(test);
                put!(self, ")");
            }
            // `rustc` writes a copy in pieces if one of these comes after it. So it does with `zip`,
            // but that isn't faster with the copy at its end.
            "steps.enumerate" if let Some(items) = copied_parts(&xs[0]) => {
                self.method(items, ".0.iter().enumerate().map(|(i, x)| (i, *x))");
            }
            "steps.filter_copied" if let Some(items) = copied_parts(&xs[0]) => {
                put!(self, "nz::steps_filter_late(");
                self.method(items, ".0.iter()");
                put!(self, ", ");
                self.expr(&xs[1]);
                put!(self, ")");
            }
            "items.collect" if rooms::is_counted(&xs[0]) => self.call("nz::items_collect_counted", xs, None),
            "items.owned" => self.method(&xs[0], ".into_iter()"),
            "items.copied" => self.method(&xs[0], ".0.iter().copied()"),
            "option.lent" => {
                let is_wide = matches!(&e.ty, Ty::Option(t) if is_wide(t));
                self.method(&xs[0], if is_wide { ".as_ref().map(nz::lend)" } else { ".as_ref()" });
            }
            "items.borrowed" => {
                let is_wide = matches!(&e.ty, Ty::Vector(t) if is_wide(t));
                self.method(&xs[0], if is_wide { ".0.iter().map(nz::lend)" } else { ".0.iter()" });
            }
            "range.start" => self.method(&xs[0], ".start"),
            "range.end" => self.method(&xs[0], ".end"),
            "items.range" => self.method(&xs[0], ".iter()"),
            // As in a loop, its end can be the largest number of the type.
            "steps.reversed" if let Some((a, b, true)) = backwards(&xs[0]) => {
                put!(self, "nz::steps_reversed(");
                self.expr(a);
                put!(self, "..=");
                self.expr(b);
                put!(self, ")");
            }
            _ => {
                let turbofish = match (n, &e.ty) {
                    ("string.parse" | "string.parse_base", Ty::Result(t, _)) => format!("::<{}>", self.ty(t)),
                    ("alloc" | "ptr.null" | "ptr.null_mut", Ty::Ptr(t, _)) => format!("::<{}>", self.ty(t)),
                    ("lanes.all" | "lanes.load", Ty::Lanes(of, n)) => format!("::<{of}, {n}>"),
                    ("lanes.from", Ty::Lanes(of, count)) => format!("::<{of}, _, {count}>"),
                    ("int.from" | "int.truncate_from" | "int.from_le_bytes" | "int.from_be_bytes", t) => {
                        format!("::<{}>", self.ty(t))
                    }
                    ("int.try_from", Ty::Result(t, _)) => format!("::<{}>", self.ty(t)),
                    _ => String::new(),
                };

                let traps = matches!(
                    n,
                    "debug_check"
                        | "vector.insert"
                        | "vector.remove"
                        | "vector.split_off"
                        | "vector.swap"
                        | "vector.slice"
                        | "vector.slice_from"
                        | "vector.cut"
                        | "vector.cut_from"
                        | "string.part"
                        | "vector.part"
                        | "vector.part_from"
                        | "vector.append"
                        | "vector.grow"
                        | "lanes.load"
                        | "lanes.store"
                        | "lanes.from"
                        | "lanes.at"
                        | "lanes.abs"
                        | "lanes.sum"
                        | "range.len"
                        | "items.sum"
                        | "items.sum_fits"
                        | "items.max"
                        | "items.min"
                        | "int.abs"
                        | "int.pow"
                        | "string.parse_base"
                        | "int.from"
                        | "int.truncate_from"
                        | "int.from_le_bytes"
                        | "int.from_be_bytes"
                        | "char.from"
                        | "option.unwrap"
                        | "atomic.fetch_add"
                        | "atomic.fetch_sub"
                        | "option.expect"
                        | "result.unwrap"
                        | "result.expect"
                );
                let f = format!("nz::{}{turbofish}", n.replace('.', "_"));
                // Both Vectors can have borrows in them.
                let (before, after) = match n {
                    "items.partition" | "items.partition_copied" => self.two_vectors(&e.ty),
                    _ => (String::new(), ""),
                };
                put!(self, "{before}");
                self.call(&f, xs, traps.then_some(&e.span));
                put!(self, "{after}");

                if n.starts_with("steps.zip")
                    && matches!(&e.ty, Ty::Vector(t) if matches!(&**t, Ty::Tuple(ts) if self.is_last_first(ts)))
                {
                    put!(self, ".map(nz::Tuple2::from)");
                }
                if n == "steps.flat_map_lent" && matches!(&e.ty, Ty::Vector(t) if is_wide(t)) {
                    put!(self, ".map(nz::lend)");
                }
                if matches!(n, "steps.chunks" | "steps.windows") {
                    let chunk = if let Ty::Vector(chunk) = &e.ty { chunk.strip() } else { &e.ty };
                    let items = if let Ty::Vector(t) = chunk { self.lasting_items(t) } else { None };

                    if let Some(t) = items {
                        put!(self, ".map(nz::borrows::<_, {t}>)");
                    }
                }
            }
        }
    }
    /// What goes around a call that gives two plain Vectors.
    fn two_vectors(&self, t: &Ty) -> (String, &'static str) {
        let Ty::Tuple(ts) = t else { return (String::new(), "") };
        let borrows = match &ts[0] {
            Ty::Vector(t) => self.lasting_items(t),
            _ => None,
        };

        match (borrows, self.is_last_first(ts)) {
            (Some(t), true) => (format!("nz::Tuple2::from(nz::both_borrow::<_, {t}>("), "))"),
            (Some(t), false) => (format!("nz::both_borrow::<_, {t}>("), ")"),
            (None, true) => ("nz::Tuple2::from(".to_string(), ")"),
            (None, false) => (String::new(), ""),
        }
    }
    fn method(&mut self, x: &Expr, m: &str) {
        put!(self, "(");
        self.expr(x);
        put!(self, "){m}");
    }
}

/// Is a borrow of this type a place and a length, `nz::Str` or `nz::List`?
fn lends_wide(t: &Ty) -> bool {
    matches!(t, Ty::Str | Ty::Vector(_))
        || matches!(t, Ty::Named(n, _) if n == crate::link::CORE_STRING || n == crate::link::CORE_VECTOR)
}
fn is_text(t: &Ty) -> bool {
    matches!(t, Ty::Str) || matches!(t, Ty::Named(n, _) if n == crate::link::CORE_STRING)
}
/// Is it such a borrow?
pub(crate) fn is_wide(t: &Ty) -> bool {
    matches!(t, Ty::Ref(t) if lends_wide(t))
}
fn wide(lifetime: &str, of: &Ty, ty: &dyn Fn(&Ty) -> String) -> String {
    match of {
        Ty::Vector(t) => format!("nz::List<{lifetime}, {}>", ty(t)),
        Ty::Named(n, of) if n == crate::link::CORE_VECTOR => format!("nz::List<{lifetime}, {}>", ty(&of[0])),
        _ => format!("nz::Str<{lifetime}>"),
    }
}
/// The borrow that this place is behind.
fn behind_wide(place: &Expr) -> Option<&Expr> {
    match &place.kind {
        Kind::Deref(x) if is_wide(&x.ty) => Some(x),
        _ => None,
    }
}
/// The borrowed text that this is the `utf8` of.
fn bytes_of(place: &Expr) -> Option<&Expr> {
    match &place.kind {
        Kind::Field(text, name) if name == "utf8" && lends_wide(&text.ty) => behind_wide(text),
        _ => None,
    }
}
/// Does this function take such a borrow?
/// The parts of `text.push_str "#{n} items"`, when they can go into `text` one by one.
pub(crate) fn pushed_parts<'e>(name: &str, given: &'e [Expr]) -> Option<&'e [Part]> {
    let ("string_push_str", [Expr { kind: Kind::RefMut(text), .. }, Expr { kind: Kind::Ref(more), .. }]) =
        (name, given)
    else {
        return None;
    };
    let Kind::Format(parts) = &more.kind else { return None };
    let leaves = |p: &Part| matches!(p, Part::Hole(x, _) if !is_quiet(x) && may_leave(&mut x.clone()));
    (is_variable(text) && !parts.iter().any(leaves)).then_some(parts)
}
/// The steps of `xs.extend (ys.map f)`, whose items can go into `xs` one by one.
pub(crate) fn extended_by_steps<'e>(name: &str, given: &'e [Expr]) -> Option<&'e [Expr]> {
    let ("vector_extend", [_, Expr { kind: Kind::RefMut(more), .. }]) = (name, given) else { return None };
    let Kind::Std("items.collect", steps) = &more.kind else { return None };
    Some(steps)
}
fn takes_wide(f: &Expr) -> bool {
    matches!(f.ty.strip(), Ty::Fn(ps, _) if ps.iter().any(is_wide))
}

/// The functions that are called in `e`.
/// Does it wait for something?
fn awaits(e: &mut Expr) -> bool {
    let mut found = matches!(e.kind, Kind::Await(_));
    e.parts(&mut |x| found = found || awaits(x));
    found
}
/// Can it go on somewhere else than after itself?
fn may_leave(e: &mut Expr) -> bool {
    let mut found = matches!(e.kind, Kind::Return(_) | Kind::Break | Kind::Continue | Kind::Await(_));
    e.parts(&mut |x| found = found || may_leave(x));
    found
}
fn called(e: &mut Expr, all: &mut HashSet<String>) {
    if let Kind::Call(name, _) = &e.kind {
        all.insert(name.clone());
    }

    e.parts(&mut |x| called(x, all));
}

/// The value that a borrow of this place is of: `make x` in `&(make x).name`.
/// And whether its end is the end of what the borrow is for.
fn borrowed_value(place: &Expr) -> (&Expr, bool) {
    match &place.kind {
        Kind::Field(x, _) | Kind::Deref(x) => borrowed_value(x),
        Kind::Index(x, _) => (borrowed_value(x).0, false),
        _ => (place, !matches!(place.kind, Kind::Local(_) | Kind::Str(_))),
    }
}
fn is_duration(t: &Ty) -> bool {
    matches!(t, Ty::Named(name, _) if name == crate::link::DURATION)
}
/// Can this only read what is there, so nobody sees when it runs?
fn is_quiet(e: &Expr) -> bool {
    match &e.kind {
        Kind::Unit | Kind::Bool(_) | Kind::Int(_) | Kind::Float(_) | Kind::Char(_) | Kind::Str(_) => true,
        Kind::Local(_) | Kind::Closure { .. } => true,
        Kind::Field(x, _) | Kind::Deref(x) | Kind::Copy(x) | Kind::Move(x) | Kind::Ref(x) => is_quiet(x),
        Kind::Arith(_, a, b, fits) => *fits && is_quiet(a) && is_quiet(b),
        Kind::Std("index.inside", xs) => is_quiet(&xs[0]),
        _ => false,
    }
}
/// The start and the end of a range that is written right here, and whether the end is in it.
fn backwards(items: &Expr) -> Option<(&Expr, &Expr, bool)> {
    let Kind::Std("items.range", xs) = &items.kind else { return None };
    let Kind::Range(a, b, inclusive) = &xs[0].kind else { return None };
    Some((a, b, *inclusive))
}
/// The Vector, if this copies its items and they have more than one part.
fn copied_parts(e: &Expr) -> Option<&Expr> {
    let Kind::Std("items.copied", xs) = &e.kind else { return None };
    let Ty::Vector(item) = e.ty.strip() else { return None };
    matches!(**item, Ty::Named(..) | Ty::Tuple(_) | Ty::Option(_) | Ty::Result(..)).then(|| &xs[0])
}
/// The bytes of a Vector and the test, if this keeps those that pass.
fn filtered_bytes(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Kind::Std("steps.filter_copied", xs) = &e.kind else { return None };
    let Kind::Std("items.copied", bytes) = &xs[0].kind else { return None };
    let is_bytes = matches!(xs[0].ty.strip(), Ty::Vector(t) if matches!(**t, Ty::Int("u8" | "i8")));
    is_bytes.then(|| (&bytes[0], &xs[1]))
}
/// Does this only compare names and numbers? Then Rust gets a `&` for a `&&`: to look at
/// both sides is faster than to jump over one, and in a loop it lets Rust look at many
/// items at a time.
fn is_quick_test(e: &Expr) -> bool {
    let is_simple = |x: &Expr| {
        matches!(x.ty, Ty::Bool | Ty::Char | Ty::Int(_) | Ty::Float(_))
            && matches!(x.kind, Kind::Local(_) | Kind::Bool(_) | Kind::Char(_) | Kind::Int(_) | Kind::Float(_))
    };

    match &e.kind {
        Kind::And(a, b) | Kind::Or(a, b) => is_quick_test(a) && is_quick_test(b),
        Kind::Not(x) => is_quick_test(x),
        Kind::Compare(_, a, b) => [a, b].iter().all(|x| matches!(&x.kind, Kind::Ref(x) if is_simple(x))),
        Kind::Copy(x) => is_simple(x),
        _ => is_simple(e),
    }
}
/// Has `ranges.rs` shown that this index needs no check?
fn is_inside(index: &Expr) -> bool {
    matches!(index.kind, Kind::Std("index.inside", _))
}
/// Is this a variable, a field of one, or a borrow of those?
fn is_variable(e: &Expr) -> bool {
    match &e.kind {
        Kind::Local(_) => true,
        Kind::Field(x, _) | Kind::Deref(x) | Kind::Ref(x) => is_variable(x),
        _ => false,
    }
}
/// Can this item be looked at once more than the program does it?
pub(crate) fn is_checkable(item: &Expr) -> bool {
    match &item.kind {
        Kind::Local(_) => true,
        Kind::Index(x, _) => x.ty != Ty::hidden() && is_checkable(x),
        Kind::Field(x, _) | Kind::Deref(x) => is_checkable(x),
        _ => false,
    }
}
/// The values without a name that `e` borrows and that have to last as long as
/// it does. Not those that Rust sees to, which it does if `is_let`.
fn find_borrowed(e: &Expr, is_let: bool, all: &mut Vec<*const Expr>) {
    match &e.kind {
        // Such a borrow is a value, which needs no place of its own.
        Kind::Ref(p) if behind_wide(p).is_some() => find_borrowed(behind_wide(p).unwrap(), is_let, all),
        Kind::Ref(p) if is_part(p) => {}
        Kind::Ref(p) | Kind::RefMut(p) => {
            let (of, lasts) = borrowed_value(p);

            if lasts && !is_part(of) {
                // Rust only sees to a `&` itself.
                if !is_let || lends_wide(&p.ty) && matches!(e.kind, Kind::Ref(_)) {
                    all.push(of);
                }

                find_borrowed(of, is_let, all);
            }
        }
        Kind::Tuple(xs) => xs.iter().for_each(|x| find_borrowed(x, is_let, all)),
        Kind::Variant(_, xs) => xs.iter().for_each(|x| find_borrowed(x, false, all)),
        Kind::Struct(fields) => fields.iter().for_each(|f| find_borrowed(&f.1, false, all)),
        Kind::If(_, a, Some(b)) => [a, b].iter().for_each(|x| find_borrowed(x, is_let, all)),
        Kind::Match(_, arms) => arms.iter().for_each(|arm| find_borrowed(&arm.body, false, all)),
        Kind::Block(_, Some(tail)) => find_borrowed(tail, is_let, all),
        _ => {}
    }
}
/// Is it a call that can give a plain Vector, where `Printer::ty` may say
/// `nz::Borrows`? Steps are only an iterator, and a part is a place.
fn makes_vector(e: &Expr) -> bool {
    match &e.kind {
        Kind::Std(n, _) if n.starts_with("steps.") || n.starts_with("string.each_") => false,
        Kind::Std("items.owned" | "items.copied" | "items.borrowed" | "items.range", _) => false,
        Kind::Std(..) => !is_part(e),
        Kind::Vector(_) | Kind::Call(..) | Kind::Await(_) => true,
        _ => false,
    }
}
fn nonzero(of: &Ty) -> bool {
    matches!(of, Ty::Named(n, _) if n == "Nozomi.Core.NonZeroU32")
}

/// Where a Block starts, which is never null. Rust keeps the `None` of a
/// `String?` there, so it needs no more memory than a String. A Map has other
/// places for it, and its entries stay out: they made `insert` 10% slower.
fn is_start(of: &Ty, field: &str) -> bool {
    is_block_start(of, field) && !is_entry_start(of, field)
}
/// A Map owns its entries, so one with longer borrows can stand in for one with
/// shorter borrows. To Rust, that is so behind a `*const T`, not a `*mut T`.
fn is_entry_start(of: &Ty, field: &str) -> bool {
    let is_entry = |t: &Ty| matches!(t, Ty::Named(n, _) if n == "Nozomi.Core.Map.Entry");
    is_block_start(of, field) && matches!(of, Ty::Named(_, items) if items.first().is_some_and(is_entry))
}
fn is_block_start(of: &Ty, field: &str) -> bool {
    field == "start" && matches!(of, Ty::Named(name, _) if crate::link::BLOCK.contains(&name.as_str()))
}
/// What turns such a field into the `*mut T` that the program sees.
fn start_as_ptr(of: &Ty, field: &str) -> &'static str {
    match field {
        _ if nonzero(of) => ".get()",
        _ if is_start(of, field) => ".as_ptr()",
        _ if is_entry_start(of, field) => ".cast_mut()",
        _ => "",
    }
}
/// How Rust names a field of this type, which isn't a tuple.
fn field_name(of: &Ty, name: &str) -> String {
    match of.strip() {
        Ty::Named(n, _) if n.starts_with("Rust.") => rust_word(name),
        _ => format!("f_{name}"),
    }
}
/// Rust's own type, with all of its borrows as long as `lifetime`.
fn all_last(ty: &str, lifetime: &str) -> String {
    if lifetime == "'_" {
        return ty.into();
    }

    let named = ty.replace('&', &format!("&{lifetime} ")).replace("'_", lifetime);
    // The ones in `nz::Borrows` have their lifetime already.
    named.replace(&format!("&{lifetime} 'static "), "&'static ")
}
/// The type parameters of a generic type.
fn generics(t: &Ty) -> Vec<String> {
    let mut out = Vec::new();
    t.params(&mut out);
    out
}
/// `<A, B>`, or nothing.
fn angled(xs: &[String]) -> String {
    if xs.is_empty() {
        String::new()
    } else {
        format!("<{}>", xs.join(", "))
    }
}
/// The Rust trait that has the operators of a Nozomi one, floats included.
fn rust_trait(name: &str) -> &str {
    match name {
        "Eq" => "PartialEq",
        "Ord" => "PartialOrd",
        n => n,
    }
}
fn held(ty: &Ty, v: &str) -> (Held, String) {
    match ty {
        Ty::Ref(_) => (Held::Ref, v.to_string()),
        Ty::RefMut(_) => (Held::Mut, format!("(&*{v})")),
        _ => (Held::Own, format!("(&{v})")),
    }
}
/// Are these the fields of a struct or a variant that stores them in a box?
fn is_boxed(fields: &[Field]) -> bool {
    fields.iter().any(|f| f.boxed)
}
/// What is in the box `b`, held as the value with that box is.
fn unboxed(held: Held, b: &str) -> String {
    match held {
        Held::Own => format!("*{b}"),
        Held::Ref => format!("&*{b}"),
        Held::Mut => format!("&mut *{b}"),
    }
}
fn all_parts(parts: impl Iterator<Item = (String, bool)>) -> (Vec<String>, bool) {
    let (parts, says_all): (Vec<String>, Vec<bool>) = parts.unzip();
    (parts, !says_all.contains(&false))
}
fn always_fits(p: &Pat) -> bool {
    match p {
        Pat::Wild | Pat::Bind(..) => true,
        Pat::Deref(_, p) | Pat::As(p, _) | Pat::Rust(_, p) => always_fits(p),
        Pat::Tuple(_, ps) => ps.iter().all(always_fits),
        Pat::Struct(_, fs) => fs.iter().all(|f| always_fits(&f.1)),
        _ => false,
    }
}
fn binds_any(p: &Pat) -> bool {
    match p {
        Pat::Bind(..) | Pat::As(..) => true,
        Pat::Deref(_, p) | Pat::Rust(_, p) => binds_any(p),
        Pat::Tuple(_, ps) | Pat::Variant(_, _, ps) => ps.iter().any(binds_any),
        Pat::Struct(_, fs) => fs.iter().any(|f| binds_any(&f.1)),
        Pat::Slice { before, rest, after, .. } => rest.is_some() || before.iter().chain(after).any(binds_any),
        _ => false,
    }
}

// ------------------------------------------------------------- rustc's errors

/// One error `rustc` found, as a Nozomi error. `code` is Rust's (`E0382`);
/// the spans are byte ranges of the generated source with their labels.
pub fn translate_error(
    out: &Output,
    code: &str,
    message: &str,
    primary: &Span,
    others: &[(Span, String)],
) -> crate::check::CheckError {
    let place = |s: &Span| out.nozomi_span(s);
    let span = place(primary).unwrap_or(0..0);
    // rustc names the variable: "borrow of moved value: `cart_12`".
    let name = message.split('`').nth(1).map(|n| n.trim_start_matches('*'));
    let name = name.and_then(source_name);
    let named = |fallback: &str| name.filter(|n| !n.is_empty()).map(|n| format!("`{n}`")).unwrap_or(fallback.into());
    let note = |needle: &str, text: &str| -> Vec<(Span, String)> {
        others
            .iter()
            .filter(|(_, l)| l.contains(needle))
            .filter_map(|(s, _)| Some((place(s)?, text.to_string())))
            .filter(|(s, _)| *s != span)
            .take(1)
            .collect()
    };

    let (code, message, notes, help) = match code {
        "E0382" | "E0381" => (
            "use-after-move",
            format!("{} was moved, so it can't be used here", named("this value")),
            note("value moved", "it was moved here"),
            Some("copy it with `.clone` where it is moved, or borrow it instead".to_string()),
        ),
        "E0499" | "E0502" | "E0505" | "E0506" | "E0503" => (
            "borrow-conflict",
            format!("{} is still borrowed, so it can't be changed or moved here", named("this value")),
            note("borrow", "it is borrowed here"),
            Some("finish using the borrow first, or copy what you need with `.clone`".to_string()),
        ),
        "E0597" | "E0716" | "E0515" | "E0521" | "E0373" => (
            "borrow-outlives-value",
            format!("{} doesn't live long enough for this borrow", named("this value")),
            vec![],
            None,
        ),
        // A Rust value can keep a borrow through a `&`, which its signature doesn't say.
        _ if out.uses_crates && message.starts_with("lifetime may not live long enough") => (
            "borrow-outlives-value",
            "this Rust value may keep a borrow that doesn't live as long as it does".to_string(),
            vec![],
            Some("do this in the function that makes the Rust value".to_string()),
        ),
        "E0277" if out.uses_crates && message.contains("cannot be shared between threads safely") => (
            "unsupported",
            "this Rust call may run on another thread, but this value can't be shared between threads".to_string(),
            vec![],
            None,
        ),
        // The checker doesn't know every bound of a Rust function.
        "E0277" if out.uses_crates => {
            ("missing-impl", format!("this Rust call needs something its types don't have: {message}"), vec![], None)
        }
        _ if out.uses_crates => {
            ("rust-crate", format!("`rustc` refused this use of a Rust crate: {message}"), vec![], None)
        }
        _ => (
            "backend",
            format!("`nozomi build` made Rust code that doesn't compile: {message}"),
            vec![],
            Some("this is a bug in the compiler, not in your program; `nozomi run` can still run it".to_string()),
        ),
    };

    crate::check::CheckError { notes, help, ..crate::check::CheckError::new(code, &span, message) }
}

impl Output {
    /// The Nozomi code the smallest piece around `span` came from.
    pub(crate) fn nozomi_span(&self, span: &Span) -> Option<Span> {
        self.map
            .iter()
            .filter(|(o, s)| o.start <= span.start && o.end >= span.end && !s.is_empty())
            .min_by_key(|(o, _)| o.len())
            .map(|m| m.1.clone())
    }

    /// The Nozomi code that a line of `source` is for: of the first piece that starts in it, or
    /// else of the one around it.
    pub(crate) fn nozomi_line(&self, line: &Span) -> Option<Span> {
        let all = || self.map.iter().chain(&self.statements).filter(|(_, s)| !s.is_empty());
        let starting = all().filter(|(o, _)| line.contains(&o.start));
        let around = all().filter(|(o, _)| o.start <= line.start && o.end >= line.end);
        let first = starting.min_by_key(|(o, _)| (o.start, std::cmp::Reverse(o.end)));
        first.or(around.min_by_key(|(o, _)| o.len())).map(|m| m.1.clone())
    }
}

/// The Rust trait for `dyn Shapes.Shape`.
fn rust_name(ty: &str) -> String {
    format!("Dyn_{}", ty.trim_start_matches("dyn ").replace('.', "_"))
}

/// Call a function that a program starts in, and say so if it fails.
fn start(p: &Program, name: &str, args: &str) -> String {
    let mut call = format!("{name}({args})");

    let f = p.fns.get(name);

    if f.is_some_and(|f| f.is_async) {
        call = format!("nz::run({call})");
    }

    match f.is_some_and(|f| matches!(f.ret, Ty::Result(..))) {
        true => format!("if let Err(e) = {call} {{ nz::fail(&e) }}"),
        false => call,
    }
}

/// `(a == b)` without the parentheses, but not `(a).b == (c)`.
pub(crate) fn without_parens(text: &str) -> &str {
    let inside = text.strip_prefix('(').and_then(|t| t.strip_suffix(')'));
    let mut depth = 0;
    let is_whole = inside.is_some_and(|inside| {
        inside.chars().all(|c| {
            depth += (c == '(') as i32 - (c == ')') as i32;
            depth >= 0
        })
    });
    inside.filter(|_| is_whole).unwrap_or(text)
}

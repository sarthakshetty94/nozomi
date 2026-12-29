//! The type checker.
//!
//! OCaml-style inference over a whole module: types flow through
//! each body, callees are checked before callers and a `rec` group
//! together. What a body leaves open is fixed by the module's call
//! sites: a number type, or a value a body only calls methods on.
//! Whatever is still open at the end is `annotation-needed`. Integer
//! literals have no default type.
//!
//! Ownership isn't checked here: `rustc` does that for `nozomi build`.

mod declarations;
mod deferred;
mod destructors;
mod exhaustive;
mod expressions;
mod hints;
mod lanes;
mod members;
mod module;
mod names;
pub mod open_types;
mod par_for;
mod patterns;
mod rust_types;
mod statements;
mod unify;

use crate::ast::*;
use crate::dyn_traits::{dyn_type, is_dyn};
use crate::fix::{Applies, Fix};
use crate::lanes::lanes;
use crate::link::written_name;
use crate::lint::Found;
use crate::rust_crates::{
    is_family, is_foreign, is_version_of, operator_key, trait_method, ASKED, INDEX, ITEM, LENT_ITEM, NEG, NOT,
};
use crate::Whole;
use exhaustive::*;
use expressions::*;
pub use hints::nearest;
use hints::{no_trait, own_word};
pub use members::{builtin_members, builtin_signature};
use module::*;
pub(crate) use names::{bound_by, refs_expr, refs_fn, refs_stmt};
pub use names::{names_after, names_in, names_in_fn};
use nozomi_syntax::parser::{is_made_up, parse_type, CHANGE_IN_CLOSURE, EVENT, SELECT};
use open_types::{is_shorthand, Place};
pub(crate) use par_for::RACE_HELP;
use par_for::*;
use std::collections::{HashMap, HashSet};
pub(crate) use unify::impl_args;

// ------------------------------------------------------------- types

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Var(u32),
    Con(String, Vec<Ty>),
    Fn(Vec<FnParam>, Box<Ty>),
    Tuple(Vec<Ty>),
    /// A type parameter inside its generic function: `T` in
    /// `let largest<T: Shape> …`. It equals only itself (rigid).
    Param(u32),
    /// After an error: unifies with anything, so one mistake gives one error.
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnParam {
    pub label: Option<String>,
    pub ty: Ty,
    pub optional: bool,
}

fn con(name: &str) -> Ty {
    Ty::Con(name.to_string(), vec![])
}
/// `async T`
fn future(awaited: Ty) -> Ty {
    Ty::Con(ASYNC.into(), vec![awaited])
}
fn unit() -> Ty {
    Ty::Tuple(vec![])
}
fn fn_ty(params: Vec<Ty>, ret: Ty) -> Ty {
    Ty::Fn(params.into_iter().map(|ty| FnParam { label: None, ty, optional: false }).collect(), Box::new(ret))
}

pub const INTS: &[&str] = &["i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "usize", "isize"];
pub const FLOATS: &[&str] = &["f32", "f64"];

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Any,
    Int,
    Float,
    Num,
}

struct VarInfo {
    link: Option<Ty>,
    kind: Kind,
    /// The span that first gave this variable a type, for "this makes it a
    /// `u64`" notes, and the span that created it.
    fixed_at: Option<Span>,
    born_at: Span,
}

#[derive(Clone, Debug)]
struct Scheme {
    vars: Vec<u32>,
    /// Type parameters, replaced by fresh variables at each use; their
    /// bounds become obligations there.
    params: Vec<u32>,
    ty: Ty,
}

impl Scheme {
    fn mono(ty: Ty) -> Self {
        Scheme { vars: vec![], params: vec![], ty }
    }
}

struct ParamInfo {
    name: String,
    bounds: Vec<String>,
    /// Its `T.Item`s: other parameters, or what `T: Container<Item = u32>`
    /// says.
    items: Vec<(String, Ty)>,
    /// For a `T.Item`: the `T` and the name.
    of: Option<(u32, String)>,
}

struct TraitInfo<'a> {
    supers: &'a [String],
    vals: Vec<&'a ValDef>,
    bodies: Vec<&'a FnDef>,
    types: Vec<&'a TypeItem>,
}

/// The traits that the compiler can write for a type.
const DERIVABLE: [&str; 7] = ["Eq", "Ord", "Hash", "Copy", "Clone", "Debug", "Default"];

/// The place of a line that isn't in the program.
const NOWHERE: Span = 0..0;

/// Traits the standard library will define; their impls on built-in types
/// are known to the checker (`builtin_impl`).
pub const STD_TRAITS: &[&str] =
    &["Eq", "Ord", "Hash", "Copy", "Clone", "Debug", "Display", "Default", "Iterator", "Drop"];

#[derive(Clone)]
struct Binding {
    scheme: Scheme,
    /// A function defined with `()`: naming it calls it.
    auto_call: bool,
}

// ------------------------------------------------------------- errors

#[derive(Debug, Clone)]
pub struct CheckError {
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub notes: Vec<(Span, String)>,
    pub help: Option<String>,
    pub fix: Option<Fix>,
    /// Where the name of a `wrapping_` method ends that an operator can
    /// replace. The fix is made later, since it needs the text.
    pub wraps: Option<usize>,
}

impl CheckError {
    pub fn new(code: &'static str, span: &Span, message: impl Into<String>) -> CheckError {
        let (span, message) = (span.clone(), message.into());
        CheckError { code, message, span, label: None, notes: vec![], help: None, fix: None, wraps: None }
    }

    /// With the names of types as the program writes them.
    pub fn with_written_names(&mut self) {
        let notes = self.notes.iter_mut().map(|n| &mut n.1);
        let edits = self.fix.iter_mut().flat_map(|f| &mut f.edits).map(|e| &mut e.new);

        for text in
            [&mut self.message].into_iter().chain(&mut self.label).chain(&mut self.help).chain(notes).chain(edits)
        {
            *text = crate::rust_crates::with_dyn_first(&text.replace(crate::link::OWN, ""));
        }
    }
}

// ------------------------------------------------------------- type definitions

struct StructInfo<'a> {
    params: Vec<String>,
    fields: Vec<(String, &'a Type)>,
    is_distinct: bool,
    is_library: bool,
}

struct VariantSig {
    name: String,
    payload: Vec<Type>,
    record: Option<Vec<String>>,
    from: bool,
}

struct EnumInfo {
    /// Where it is, or 0 for one of the language itself.
    at: usize,
    params: Vec<String>,
    variants: Vec<VariantSig>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum NodeId {
    Free(usize),
    Method(usize),
    /// A trait's default method, checked once with `Self` abstract.
    Default(usize),
}

/// A field in a literal, with the type and the place of its value.
type GivenField = (String, Ty, Span);

enum Deferred {
    Member {
        recv: Ty,
        name: String,
        result: Ty,
        span: Span,
        trusted: bool,
    },
    /// `dyn &value`, where a `result` is needed.
    Dyn {
        value: Ty,
        result: Ty,
        span: Span,
    },
    Index {
        base: Ty,
        idx: Ty,
        result: Ty,
        span: Span,
    },
    Iter {
        coll: Ty,
        elem: Ty,
        span: Span,
    },
    /// What `xs.zip` and `xs.extend` take: a Vector, a Range or an iterator.
    /// It is a Vector when the function doesn't say.
    Items {
        given: Ty,
        elem: Ty,
        span: Span,
    },
    /// Both sides of an `&&` or `||`: a `bool` or an integer. It is a `bool`
    /// when the function doesn't say.
    Logic {
        sides: Ty,
        span: Span,
    },
    /// A variant that several enums have: where it is used decides.
    Variant {
        name: String,
        ty: Ty,
        payload: Vec<Ty>,
        span: Span,
    },
    /// The same for one with named values.
    RecordVariant {
        name: String,
        ty: Ty,
        fields: Vec<GivenField>,
        span: Span,
    },
    /// `try` without a label: the error converts into the function's error
    /// type, directly or through a `from` variant.
    Convert {
        from: Ty,
        to: Ty,
        span: Span,
    },
    /// `tasks.spawn child`: it gives `()`, or a `Result` with the error of the
    /// scope.
    Spawn {
        child: Ty,
        error: Ty,
        span: Span,
    },
    /// `Task.scope`: its `result` has the errors of its tasks.
    Scope {
        result: Ty,
        error: Ty,
        span: Span,
    },
    /// `result` is the `T.Item` of `T`, once that is known.
    Item {
        of: Ty,
        name: String,
        result: Ty,
        span: Span,
    },
    /// `is` is an associated type of a Rust trait, once `args` are known.
    Family {
        name: String,
        args: Vec<Ty>,
        is: Ty,
        span: Span,
    },
    /// `ty` must implement trait `tr`: from `==`, `<`, `#{x}`, or a bound
    /// on the type parameter `param` of a generic that was called.
    Impl {
        ty: Ty,
        tr: String,
        span: Span,
        param: Option<u32>,
    },
}

struct MatchRecord<'a> {
    span: Span,
    ty: Ty,
    arms: Vec<(&'a Pat, bool)>,
    what: String,
}

/// A pattern with no other arm to go to, so it has to match every value.
struct OnlyPattern<'a> {
    pat: &'a Pat,
    ty: Ty,
    help: &'static str,
}

/// What is around this code, for the jumps it can make.
#[derive(Clone, Copy, PartialEq)]
enum Jumps {
    OutsideLoops,
    InLoop,
    /// Right in the body of a `par for`: no jump has a meaning.
    InPar,
    /// In a loop inside that body: `break` and `continue` leave that loop.
    InInnerLoop,
}

impl Jumps {
    fn in_loop(self) -> Jumps {
        match self {
            Jumps::OutsideLoops | Jumps::InLoop => Jumps::InLoop,
            Jumps::InPar | Jumps::InInnerLoop => Jumps::InInnerLoop,
        }
    }
}

struct RetCtx {
    ret: Ty,
    /// Can it `await`?
    awaits: Awaits,
}

#[derive(Clone, Copy, PartialEq)]
enum Awaits {
    No,
    /// A `fun`.
    Closure,
    Yes,
    /// The statements of a script, which become `async` when one does.
    AtTop,
}

/// What the checker learned that the interpreter uses: the integer type of
/// each arithmetic operation, by its span, so a `u8` traps at 256.
#[derive(Debug, Default, Clone)]
pub struct Facts {
    pub int_ops: HashMap<Span, &'static str>,
    /// Where a number or an operation is an `f32`.
    pub singles: HashSet<Span>,
    /// And where it is an `f64`.
    pub doubles: HashSet<Span>,
    /// The enum of each `.Variant`, by its span: two enums can have
    /// variants of the same name.
    pub variants: HashMap<Span, String>,
    /// The enum and the variant that each `try` wraps its error in, if it does.
    pub wrapped_errors: HashMap<Span, (String, String)>,
    /// The types of `main`'s parameters: what the command line is read as.
    pub main: Vec<Ty>,
    /// The type each `m[k].push x` starts an entry with.
    pub map_entries: HashMap<Span, String>,
    /// The `m[k]` of each `m[k] = x`, where `m` is a Map or a SortedMap.
    pub map_targets: HashSet<Span>,
    /// The program has a `par for`, which the interpreter runs on one core.
    pub is_parallel: bool,
    /// Has it an `async` function or an `await`?
    pub is_async: bool,
}

/// Every type the checker found, for the backends (`lower/`). Nodes are
/// keyed by address, so the `File` must not move while this is used.
#[derive(Default)]
pub struct Typed<'a> {
    /// The type of each expression.
    pub exprs: HashMap<*const Expr, Ty>,
    /// The type of each function, method and local function; a receiver is
    /// the first parameter.
    pub fns: HashMap<*const FnDef, Ty>,
    pub free_fns: HashMap<String, &'a FnDef>,
    /// The name of the library's `SortedMap`, whose entries are places.
    /// The program may have a type of its own with that name.
    pub sorted_map: Option<String>,
    /// The same for `Set`.
    pub set: Option<String>,
    /// Methods by type name, with the trait they implement.
    pub methods: HashMap<String, Vec<(&'a FnDef, Option<String>)>>,
    /// Default methods by trait name.
    pub defaults: HashMap<String, Vec<&'a FnDef>>,
    /// The type parameter that stands for `Self` in each trait.
    pub trait_self: HashMap<String, Ty>,
    /// Type name -> the traits it implements.
    pub impls: HashMap<String, Vec<String>>,
    /// The name and the bounds of each type parameter.
    pub params: Vec<(String, Vec<String>)>,
    /// The parameters that are the `T.Item` of another one.
    pub param_items: HashMap<u32, (u32, String)>,
    /// What each `impl` says `Item` is, by the type's name.
    pub items: Items<'a>,
    /// What a trait says that a method without a written type returns.
    pub promised: HashMap<*const FnDef, &'a ValDef>,
    /// Where the program calls a method of a Rust trait on a Nozomi value.
    pub trait_calls: HashSet<Span>,
    /// Which version of a Rust method a call means, if it isn't the first one.
    pub versions: HashMap<Span, String>,
    /// The type that each `T.default` and `Self.zero` asks.
    pub asked: HashMap<Span, Ty>,
    /// The type of each function in an `impl` that has no `self`.
    pub self_types: HashMap<*const FnDef, Ty>,
    /// Does the script `await` outside its functions?
    pub awaits_at_top: bool,
}

/// `type Item = u32` in an `impl`, by the type's name and its own.
pub type Items<'a> = HashMap<(String, String), (&'a ImplDef, &'a Type)>;

pub struct Checker<'a> {
    params: Vec<ParamInfo>,
    traits: HashMap<String, TraitInfo<'a>>,
    /// Type name -> the traits it implements (impls and `deriving`).
    impls: HashMap<String, Vec<String>>,
    /// `impl<T: Show> Show for Held<T>`: for (`Held`, `Show`), what each type
    /// argument has to have.
    conditions: HashMap<(String, String), Vec<Vec<String>>>,
    /// Top-level `val` lines by function name.
    vals: HashMap<String, &'a ValDef>,
    /// Trait default methods: (trait, def).
    default_defs: Vec<(String, &'a FnDef)>,
    /// Each trait's abstract `Self`.
    trait_self: HashMap<String, Ty>,
    promised: HashMap<*const FnDef, &'a ValDef>,
    impl_defs: Vec<&'a ImplDef>,
    items: Items<'a>,
    int_ops: Vec<(Span, Ty)>,
    variant_enums: HashMap<Span, String>,
    /// See `Facts::wrapped_errors`.
    wrapped_errors: HashMap<Span, (String, String)>,
    int_lits: Vec<(Span, Whole, Ty)>,
    /// The `let`s of a name without a type, which is where a number gets one.
    untyped: Vec<(Span, Ty)>,
    /// The call in an `assert` that ends with a message, if one does, and what
    /// to take away to leave the message out.
    message_of_assert: Option<(Span, Span)>,
    /// The values that nothing takes: a statement, or the end of a loop's body.
    ignored: Vec<(Span, Ty, Vec<Span>)>,
    /// Where an `ignorable val` is named.
    ignorable: HashSet<Span>,
    /// The items of `for _ in 0..10`.
    never_seen: Vec<Ty>,
    /// What the call around the next closure passes it.
    closure_params: Vec<Ty>,
    /// `u32.from x`: where, `u32`, `from`, and the type of `x`.
    conversions: Vec<(Span, String, String, Ty)>,
    vars: Vec<VarInfo>,
    scopes: Vec<HashMap<String, Binding>>,
    structs: HashMap<String, StructInfo<'a>>,
    enums: HashMap<String, EnumInfo>,
    /// The enums that have a variant with this name.
    enums_with: HashMap<String, Vec<String>>,
    /// Methods by type name: (method name, its node).
    methods: HashMap<String, Vec<(String, NodeId)>>,
    /// The names of those with a `&mut self`.
    changing: HashSet<&'a str>,
    free_fns: Vec<&'a FnDef>,
    /// Where each of them is.
    free_by_name: HashMap<&'a str, usize>,
    /// The impls of Rust's operators, by operator.
    operators: HashMap<&'static str, Vec<NodeId>>,
    /// Methods in impls: (type name, def, the impl's trait).
    method_defs: Vec<(String, &'a FnDef, Option<String>)>,
    /// The impl each of them is in.
    method_impls: Vec<&'a ImplDef>,
    /// The type parameters of each impl.
    impl_params: HashMap<*const ImplDef, HashMap<String, Ty>>,
    node_ty: HashMap<NodeId, Scheme>,
    checked: HashSet<NodeId>,
    /// The constant that is being checked.
    in_constant: Option<&'a str>,
    deferred: Vec<Deferred>,
    /// From where a shift with the wrong type shows, to its amount.
    shifts: HashMap<(usize, usize), Span>,
    matches: Vec<MatchRecord<'a>>,
    only_patterns: Vec<OnlyPattern<'a>>,
    holes: Vec<(Span, Ty)>,
    ret: Vec<RetCtx>,
    /// How many scopes were open where the `par for` around this code
    /// began: names from those scopes are shared between its threads.
    par_depth: usize,
    /// Does a `break` leave the loop around this code?
    breaks: bool,
    /// Does the last `while` only end with a `return`?
    is_endless: bool,
    /// Inside an `unsafe`.
    trusted: bool,
    interfaces: &'a [Interface],
    /// The standard library's part of the text.
    library: &'a [Span],
    /// See `Typed::sorted_map`.
    sorted_map: Option<String>,
    set: Option<String>,
    /// Methods of Rust types that can't be used, and why.
    refused: Option<&'a HashMap<String, String>>,
    /// The types of Rust crates that the program never names.
    unnamed: Option<&'a HashSet<String>>,
    versions: HashMap<Span, String>,
    aliased: Option<&'a HashMap<Span, (Vec<String>, Type)>>,
    /// The associated types of Rust's traits: for these types, it is that one.
    families: HashMap<String, Vec<(Vec<Ty>, Ty)>>,
    /// A type is read that is for any `T`, so its associated types stay open.
    is_scheme: bool,
    /// See `File::shapes`.
    shapes: Option<&'a HashMap<String, Type>>,
    /// See `File::rust_traits`.
    rust_traits: Option<&'a HashMap<String, Vec<Having>>>,
    /// Methods of Rust traits for Nozomi's own types, by name.
    trait_methods: HashMap<String, Vec<NodeId>>,
    /// Where they are used.
    trait_calls: HashSet<Span>,
    asked: HashMap<Span, Ty>,
    self_types: HashMap<*const FnDef, Ty>,
    /// The type parameters each function's annotations can name.
    fn_generics: HashMap<*const FnDef, HashMap<String, Ty>>,
    /// Those of the functions around the code being checked.
    generics: Vec<HashMap<String, Ty>>,
    /// `m[k].push x`: the type an entry starts as.
    map_entries: Vec<(Span, Ty)>,
    map_targets: HashSet<Span>,
    /// Each `m[k]` that something changes a part of.
    changed_entries: HashSet<Span>,
    /// Calls with labels of what isn't known yet: the callee, the arguments.
    late_calls: Vec<(Ty, Vec<(Option<String>, Ty, Span)>)>,
    /// The arguments that are a name or a literal.
    plain_args: HashSet<Span>,
    /// Each `text.contains` and the like.
    searches: HashSet<Span>,
    /// The `','` in `text.split ','`, by its `text.split`.
    written_chars: HashMap<Span, (Span, char)>,
    is_eval: bool,
    is_parallel: bool,
    is_async: bool,
    awaits_at_top: bool,
    /// The next closure is the one that `Task.scope` takes.
    is_scope: bool,
    /// The error type of each task scope whose result has none.
    calm_scopes: Vec<(Ty, Span)>,
    /// What each `select` waits for.
    events: Vec<&'a Expr>,
    /// How many values the variant about to be checked is given.
    variant_args: usize,
    jumps: Jumps,
    self_ty: Vec<Ty>,
    expr_types: HashMap<*const Expr, Ty>,
    local_fns: Vec<(*const FnDef, Ty)>,
    /// What is written without a type; only collected for `open_types`.
    open: Option<Vec<open_types::Open>>,
    pub errors: Vec<CheckError>,
}

/// Check a whole file. Returns every error found, in source order.
pub fn check_file(file: &File) -> Vec<CheckError> {
    check_file_facts(file).0
}

/// Check a whole file; also return the facts the interpreter uses.
pub fn check_file_facts(file: &File) -> (Vec<CheckError>, Facts) {
    let (errors, facts, ..) = check_file_typed(file);
    (errors, facts)
}

/// What comes after `link::EVAL` to print the value of this expression, once it has no error.
pub fn printed_as(file: &File) -> Result<&'static str, Vec<CheckError>> {
    let mut c = Checker::new();
    c.check(file);

    if !c.errors.is_empty() {
        c.errors.sort_by_key(|e| e.span.start);
        return Err(c.errors);
    }

    let main = c.free_fns.iter().find(|f| f.name == "main").copied();
    let typed = c.typed();
    let value = main.and_then(crate::link::last_value).map(|value| &typed.exprs[&(value as *const _)]);

    Ok(match value.filter(|t| **t != unit()) {
        Some(t) if c.implements(t, "Display") == Some(true) => ":",
        Some(_) => ":?",
        None => "",
    })
}

/// Check a whole file and keep every type, for the backends.
pub fn check_file_typed(file: &File) -> (Vec<CheckError>, Facts, Typed<'_>, Found) {
    let mut c = Checker::new();
    c.check(file);
    let typed = c.typed();
    let main = file.items.iter().rev().find_map(|item| match item {
        Stmt::Fns { fns, .. } => fns.iter().find(|f| f.name == "main"),
        _ => None,
    });

    if let Some(main) = main.filter(|_| !file.is_eval) {
        c.check_main(main, &typed);
    }

    let mut found = Found::default();

    if c.errors.is_empty() {
        found = crate::lint::walk(file, &typed, |t| c.show(t));
    }

    let mut facts = Facts {
        variants: std::mem::take(&mut c.variant_enums),
        wrapped_errors: std::mem::take(&mut c.wrapped_errors),
        ..Facts::default()
    };

    for (span, t) in std::mem::take(&mut c.int_ops) {
        if let Ty::Con(n, _) = c.resolve(&t) {
            if let Some(name) = INTS.iter().find(|i| **i == n) {
                facts.int_ops.insert(span, *name);
            } else if n == "f32" {
                facts.singles.insert(span);
            } else if n == "f64" {
                facts.doubles.insert(span);
            }
        }
    }

    if let Some(Ty::Fn(params, _)) = main.and_then(|main| typed.fns.get(&(main as *const _))) {
        facts.main = params.iter().map(|p| p.ty.clone()).collect();
    }

    facts.is_parallel = c.is_parallel;
    facts.is_async = c.is_async;

    facts.map_targets = std::mem::take(&mut c.map_targets);

    for (span, t) in std::mem::take(&mut c.map_entries) {
        match c.resolve(&t) {
            Ty::Con(n, _) if matches!(n.as_str(), "Vector" | "Map" | "String") || c.is_set_or_map(&n) => {
                drop(facts.map_entries.insert(span, n))
            }
            Ty::Error | Ty::Var(_) => {}
            t => {
                let s = c.show(&t);
                let e = c.error("type-mismatch", &span, format!("a new entry can't start as an empty `{s}`"));
                e.help = Some("put a value in with `m[k] = …` first, or look it up with `m.get k`".into());
            }
        }
    }

    for test in &file.tests {
        c.check_test(&test.name, &typed);
    }

    let mut errors = c.errors;
    // What the library's code says doesn't help.
    let is_shown = |at: &Span| *at != NOWHERE && !file.library.iter().any(|part| part.contains(&at.start));

    for e in &mut errors {
        e.notes.retain(|n| is_shown(&n.0));
        e.with_written_names();
    }

    if errors.iter().any(|e| is_shown(&e.span)) {
        errors.retain(|e| is_shown(&e.span));
    }

    errors.sort_by_key(|e| e.span.start);
    (errors, facts, typed, found)
}

/// `$body` with `$t` as the Rust type of this name. A `usize` has 64 bits, also
/// where the compiler itself runs with 32, as in a browser.
macro_rules! by_int_type {
    ($name:expr, $t:ident => $body:expr) => {
        by_int_type!(@ $name, $t, $body, i8 i16 i32 i64 i128 u8 u16 u32 u64 u128)
    };
    (@ $name:expr, $t:ident, $body:expr, $($of:ident)*) => {
        match $name {
            $(stringify!($of) => { type $t = $of; $body })*
            "usize" => { type $t = u64; $body }
            "isize" => { type $t = i64; $body }
            other => unreachable!("`{other}` isn't a whole number type"),
        }
    };
}
pub(crate) use by_int_type;

/// What a call gives in the end: the value in a future or a `Result`.
fn unwrapped(mut t: &Ty) -> &Ty {
    while let Ty::Con(n, of) = t {
        if n != ASYNC && n != "Result" {
            break;
        }

        t = &of[0];
    }

    t
}

/// The smallest and largest number of an integer type.
pub fn int_range(name: &str) -> (Whole, Whole) {
    by_int_type!(name, T => (T::MIN.into(), T::MAX.into()))
}

impl<'a> Checker<'a> {
    fn new() -> Self {
        let mut c = Checker {
            params: Vec::new(),
            traits: HashMap::new(),
            impls: HashMap::new(),
            conditions: HashMap::new(),
            vals: HashMap::new(),
            default_defs: Vec::new(),
            trait_self: HashMap::new(),
            promised: HashMap::new(),
            impl_defs: Vec::new(),
            items: HashMap::new(),
            int_ops: Vec::new(),
            variant_enums: HashMap::new(),
            wrapped_errors: HashMap::new(),
            par_depth: 0,
            breaks: false,
            is_endless: false,
            trusted: false,
            interfaces: &[],
            library: &[],
            sorted_map: None,
            set: None,
            refused: None,
            unnamed: None,
            shapes: None,
            rust_traits: None,
            trait_methods: HashMap::new(),
            trait_calls: HashSet::new(),
            versions: HashMap::new(),
            aliased: None,
            families: HashMap::new(),
            is_scheme: false,
            asked: HashMap::new(),
            self_types: HashMap::new(),
            fn_generics: HashMap::new(),
            generics: Vec::new(),
            map_entries: Vec::new(),
            map_targets: HashSet::new(),
            changed_entries: HashSet::new(),
            late_calls: Vec::new(),
            plain_args: HashSet::new(),
            searches: HashSet::new(),
            written_chars: HashMap::new(),
            is_eval: false,
            is_parallel: false,
            is_async: false,
            is_scope: false,
            awaits_at_top: false,
            calm_scopes: Vec::new(),
            events: Vec::new(),
            variant_args: 0,
            jumps: Jumps::OutsideLoops,
            int_lits: Vec::new(),
            untyped: Vec::new(),
            message_of_assert: None,
            ignored: Vec::new(),
            ignorable: HashSet::new(),
            never_seen: Vec::new(),
            closure_params: Vec::new(),
            conversions: Vec::new(),
            vars: Vec::new(),
            scopes: vec![HashMap::new()],
            structs: HashMap::new(),
            enums: HashMap::new(),
            methods: HashMap::new(),
            changing: HashSet::new(),
            free_fns: Vec::new(),
            free_by_name: HashMap::new(),
            enums_with: HashMap::new(),
            operators: HashMap::new(),
            method_defs: Vec::new(),
            method_impls: Vec::new(),
            impl_params: HashMap::new(),
            node_ty: HashMap::new(),
            checked: HashSet::new(),
            in_constant: None,
            deferred: Vec::new(),
            shifts: HashMap::new(),
            matches: Vec::new(),
            only_patterns: Vec::new(),
            holes: Vec::new(),
            ret: Vec::new(),
            self_ty: Vec::new(),
            expr_types: HashMap::new(),
            local_fns: Vec::new(),
            open: None,
            errors: Vec::new(),
        };
        let t = |s: &str| parse_type(s).unwrap();
        c.enums.insert(
            "Option".into(),
            EnumInfo {
                at: 0,
                params: vec!["T".into()],
                variants: vec![
                    VariantSig { name: "Some".into(), payload: vec![t("T")], record: None, from: false },
                    VariantSig { name: "None".into(), payload: vec![], record: None, from: false },
                ],
            },
        );
        c.enums.insert(
            "Result".into(),
            EnumInfo {
                at: 0,
                params: vec!["T".into(), "E".into()],
                variants: vec![
                    VariantSig { name: "Ok".into(), payload: vec![t("T")], record: None, from: false },
                    VariantSig { name: "Err".into(), payload: vec![t("E")], record: None, from: false },
                ],
            },
        );
        c
    }

    fn typed(&mut self) -> Typed<'a> {
        // A float nothing fixes is an `f64`, as the interpreter has it.
        for v in &mut self.vars {
            if v.link.is_none() && v.kind == Kind::Float {
                v.link = Some(con("f64"));
            }
        }

        let mut t = Typed { impls: self.impls.clone(), trait_self: self.trait_self.clone(), ..Typed::default() };
        t.awaits_at_top = self.awaits_at_top;
        t.sorted_map = self.sorted_map.clone();
        t.set = self.set.clone();
        t.promised = std::mem::take(&mut self.promised);
        t.trait_calls = std::mem::take(&mut self.trait_calls);
        t.versions = std::mem::take(&mut self.versions);

        for (span, of) in std::mem::take(&mut self.asked) {
            if !self.has_open(&of) {
                t.asked.insert(span, self.zonk(&of));
            }
        }

        t.params = self.params.iter().map(|p| (p.name.clone(), p.bounds.clone())).collect();
        t.param_items = self.params.iter().enumerate().filter_map(|(i, p)| Some((i as u32, p.of.clone()?))).collect();
        t.items = self.items.clone();

        for (e, ty) in std::mem::take(&mut self.expr_types) {
            t.exprs.insert(e, self.zonk(&ty));
        }

        for (f, ty) in std::mem::take(&mut self.local_fns) {
            t.fns.insert(f, self.zonk(&ty));
        }

        for (def, ty) in std::mem::take(&mut self.self_types) {
            t.self_types.insert(def, self.zonk(&ty));
        }

        for (id, s) in &self.node_ty {
            t.fns.insert(self.node_def(*id), self.zonk(&s.ty));
        }

        for f in &self.free_fns {
            t.free_fns.insert(f.name.clone(), f);
        }

        for (ty, f, tr) in &self.method_defs {
            t.methods.entry(ty.clone()).or_default().push((f, tr.clone()));
        }

        for (tr, f) in &self.default_defs {
            t.defaults.entry(tr.clone()).or_default().push(f);
        }

        t
    }

    fn error(&mut self, code: &'static str, span: &Span, message: impl Into<String>) -> &mut CheckError {
        self.errors.push(CheckError::new(code, span, message));
        self.errors.last_mut().unwrap()
    }

    /// Can a `to` be made from a `t`?
    fn check_conversion(&mut self, span: &Span, to: &str, name: &str, t: &Ty) {
        let from = match self.resolve(t) {
            Ty::Con(from, _) => from,
            Ty::Var(v) if self.vars[v as usize].kind == Kind::Float => "f64".into(),
            Ty::Var(_) | Ty::Error => return,
            _ => String::new(),
        };

        let is_float = FLOATS.contains(&from.as_str());
        let is_int = INTS.contains(&from.as_str());
        let is_possible = is_int
            || match to {
                "String" | "Vector" => true,
                "f32" | "f64" => is_float,
                "char" => false,
                _ if name == "truncate_from" => is_float,
                _ => from == "char" || from == "bool",
            };
        if is_possible {
            if name == "from" && !always_fits(&from, to) {
                let message = format!("`{to}.from` can't take a `{from}`: not every `{from}` fits a `{to}`");
                let other = if to == "char" { "" } else { &format!(", and `{to}.truncate_from x` keeps what fits") };
                self.error("type-mismatch", span, message).help =
                    Some(format!("`{to}.try_from x` gives a Result{other}"));
            }

            return;
        }

        let shown = self.show(t);
        let shown = if shown == "{float}" { "f64".into() } else { shown };

        let help = match from.as_str() {
            _ if is_float && INTS.contains(&to) => Some(format!(
                "`{to}.truncate_from x` drops what is after the point; `{to}.truncate_from x.round` rounds"
            )),
            _ if self.wraps(t).is_some() => Some("what is in it is `.value`".into()),
            "String" => Some("`.parse` reads a number from text".into()),
            _ => None,
        };

        self.error("type-mismatch", span, format!("`{to}.{name}` can't take a `{shown}`")).help = help;
    }

    /// A test that gives something back checks nothing.
    fn check_test(&mut self, name: &str, typed: &Typed) {
        let Some(def) = typed.free_fns.get(name) else { return };
        let Some(Ty::Fn(_, ret)) = typed.fns.get(&(*def as *const _)) else { return };
        let ret = unwrapped(ret);

        if matches!(ret, Ty::Error | Ty::Var(_)) || *ret == unit() {
            return;
        }

        let shown = self.show(ret);
        let e = self.error(
            "wrong-test",
            &expressions::last_expr_span(&def.body),
            format!("nothing looks at this `{shown}`"),
        );
        e.help = Some("a test says what has to be true with `assert …`".into());
    }

    fn check_main(&mut self, main: &FnDef, typed: &Typed) {
        let Some(Ty::Fn(params, ret)) = typed.fns.get(&(main as *const _)) else { return };

        for (p, param) in main.params.iter().zip(params) {
            let item = match &param.ty {
                Ty::Con(n, args) if n == "Vector" && p.label.is_none() => &args[0],
                // Without the flag, it's `None`. A `bool` is `false` without it.
                Ty::Con(n, args) if n == "Option" && p.label.is_some() && args[0] != con("bool") => &args[0],
                ty => ty,
            };

            let supported = match item {
                Ty::Con(n, _) => {
                    INTS.contains(&n.as_str())
                        || FLOATS.contains(&n.as_str())
                        || matches!(n.as_str(), "String" | "str" | "bool" | "char")
                }
                Ty::Var(_) | Ty::Error => true,
                Ty::Tuple(parts) => parts.is_empty(),
                _ => false,
            };

            if !supported {
                let shown = self.show(&param.ty);
                let kind = if p.label.is_some() { "flag" } else { "argument" };
                let message = format!("the command line can't give `main` a `{shown}` {kind}");
                let e = self.error("type-mismatch", &p.pat.span, message);
                e.help = Some("use text, a number, a character or a bool, or a positional Vector of them".into());
            }
        }

        // A script that ends with `let main = fun …` binds it and stops.
        let bound = match &main.body.kind {
            ExprKind::Block(stmts) if crate::lower::is_script(main) => match stmts.last() {
                Some(Stmt::Let { pat, value, .. }) => {
                    matches!(&pat.kind, PatKind::Bind { name, .. } if name == "main").then_some(value)
                }
                _ => None,
            },
            _ => None,
        };

        let (ty, span) = match bound {
            Some(value) => (&typed.exprs[&(value as *const _)], value.span.clone()),
            None => (&**ret, expressions::last_expr_span(&main.body)),
        };

        if matches!(unwrapped(ty), Ty::Fn(..)) {
            let message = "`main` must be a function with no parameters, or with the arguments of the command \
                           line: this one gives a function, which nothing calls";
            let e = self.error("type-mismatch", &span, message);
            e.help = Some("write `let main () =`, with what the program does on the lines below it".into());
        }
    }

    fn finish(&mut self) {
        for t in std::mem::take(&mut self.never_seen) {
            if let Ty::Var(v) = self.resolve(&t) {
                if self.vars[v as usize].kind == Kind::Int {
                    self.expect(&con("i64"), &t, &NOWHERE);
                }
            }
        }

        // Literals that don't fit their type.
        for (span, t, calls) in std::mem::take(&mut self.ignored) {
            let t = self.resolve(&t);

            if t == unit() || matches!(t, Ty::Var(_) | Ty::Error) {
                continue;
            }

            if let Ty::Fn(params, _) = &t {
                let is_called_alone = params.iter().all(|p| p.ty == unit());
                let e = self.error("unused-result", &span, "this is a function, and nothing calls it");
                e.fix = Fix::insert(Applies::Maybe, span.end, " ()").filter(|_| is_called_alone);
                e.help = e.fix.is_none().then(|| "give it its arguments".into());
                continue;
            }

            if self.is_future(&t) {
                self.unused_future(&span, "run it here with `await`, or next to other tasks with `tasks.spawn`");
                continue;
            }

            if calls.iter().all(|call| self.ignorable.contains(call)) {
                continue;
            }

            let shown = self.show(&t);
            let e = self.error("unused-result", &span, format!("this gives a `{shown}` that nothing uses"));
            e.help = Some("use it, or throw it away with `_ = …`".into());
            e.fix = Fix::insert(Applies::Maybe, span.start, "_ = ");
        }

        for (error, span) in std::mem::take(&mut self.calm_scopes) {
            let error = self.resolve(&error);

            if !matches!(error, Ty::Var(_) | Ty::Error) && error != unit() {
                let error = self.show(&error);
                let message = format!("a task in this scope can fail with a `{error}`, and the scope doesn't say so");
                self.error("type-mismatch", &span, message).help = Some("end the scope with `Ok ()`".into());
            }
        }

        for event in std::mem::take(&mut self.events) {
            if !self.is_event(event) {
                let message = "a `select` can't wait for this: it may be stopped halfway, and then work is lost";
                self.error("type-mismatch", &event.span, message).help = Some(
                    "it can wait for `recv`, `accept`, `read` and `Time.sleep`: do other work in a task that sends its result to a channel"
                        .into(),
                );
            }
        }

        let literals = std::mem::take(&mut self.int_lits);

        for (span, n, t) in &literals {
            if let Ty::Con(name, _) = self.resolve(t) {
                if INTS.contains(&name.as_str()) {
                    let (lo, hi) = int_range(&name);

                    if *n < lo || *n > hi {
                        let e = self.error("type-mismatch", span, format!("`{n}` doesn't fit in a `{name}`"));
                        e.label = Some(format!("a `{name}` holds {lo} to {hi}"));
                    }
                }
            }
        }

        for (span, to, name, t) in std::mem::take(&mut self.conversions) {
            self.check_conversion(&span, &to, &name, &t);
        }

        // Typed holes report what they need.
        for (span, t) in std::mem::take(&mut self.holes) {
            let s = self.show(&t);
            let e = self.error("typed-hole", &span, format!("this hole needs a value of type `{s}`"));
            e.label = Some(format!("expected `{s}`"));
        }

        // Exhaustiveness.
        for m in std::mem::take(&mut self.matches) {
            let ty = self.zonk(&m.ty);

            if matches!(ty, Ty::Var(_) | Ty::Error) || m.arms.iter().any(|(p, _)| self.is_broken(p)) {
                continue;
            }

            let mut rows: Vec<Vec<SPat>> = Vec::new();

            for (p, is_guarded) in &m.arms {
                let sides = expand_or(&self.simplify(p));

                if !sides.iter().any(|s| self.is_useful(&rows, std::slice::from_ref(s), std::slice::from_ref(&ty))) {
                    let e = self.error("unreachable-arm", &p.span, "this arm never matches");
                    e.label = Some("the arms above it take all of this".into());
                    e.help = Some("remove it, or move it up".into());
                }

                if !is_guarded {
                    rows.extend(sides.into_iter().map(|s| vec![s]));
                }
            }

            if let Some(w) = self.missing(&rows, std::slice::from_ref(&ty)) {
                let tname = self.show(&ty);

                let (message, event) = match m.what.as_str() {
                    "`select`" => (format!("the arms for this don't cover every `{tname}`"), " <- …"),
                    what => (format!("this {what} doesn't cover every `{tname}`"), ""),
                };

                let e = self.error("non-exhaustive", &m.span, message);
                e.label = Some(format!("not matched: `{}`", w[0]));
                e.help =
                    Some(format!("add the missing arm, with a typed hole for its result: `| {}{event} -> ???`", w[0]));
            }
        }

        for only in std::mem::take(&mut self.only_patterns) {
            let ty = self.zonk(&only.ty);

            if matches!(ty, Ty::Var(_) | Ty::Error) || self.is_broken(only.pat) {
                continue;
            }

            let rows: Vec<Vec<SPat>> = expand_or(&self.simplify(only.pat)).into_iter().map(|s| vec![s]).collect();

            if let Some(w) = self.missing(&rows, std::slice::from_ref(&ty)) {
                let e = self.error("non-exhaustive", &only.pat.span, "this pattern doesn't always match");
                e.label = Some(format!("not matched: `{}`", w[0]));
                e.help = Some(only.help.into());
            }
        }

        // Numbers with no type, reported once each.
        let mut seen = HashSet::new();

        for v in 0..self.vars.len() {
            if self.vars[v].link.is_some() {
                continue;
            }

            let kind = self.vars[v].kind;

            if matches!(kind, Kind::Int | Kind::Num) && seen.insert(v) {
                let span = self.vars[v].born_at.clone();

                if self.errors.iter().any(|e| e.span == span) {
                    continue;
                }

                let bound = self.untyped.iter().filter(|(_, t)| self.resolve(t) == Ty::Var(v as u32));
                let span = bound.map(|(at, _)| at).min_by_key(|at| at.start).cloned().unwrap_or(span);
                let literal = literals.iter().find(|(_, _, t)| self.resolve(t) == Ty::Var(v as u32));
                let help = match literal {
                    Some((_, n, _)) => format!("write its type after the digits, as in `{n}{}`", type_for(*n)),
                    None => "write the type of a name or parameter that it flows into, as in `let n: u32 = …`".into(),
                };
                let e = self.error("annotation-needed", &span, "the type of this number isn't known");
                e.label = Some("integers have no default type".into());
                e.help = Some(help);
            }
        }

        // Many literals can share one open type; keep the first per line.
        let mut lines = HashSet::new();
        self.errors
            .retain(|e| e.code != "annotation-needed" || !e.message.contains("number") || lines.insert(e.span.start));
    }
}

/// A type for the example in a help: the usual one that `n` fits in.
fn type_for(n: Whole) -> &'static str {
    let types = if n.is_negative() { ["i32", "i64", "i128"] } else { ["u32", "u64", "u128"] };
    let fits = |t: &&str| (int_range(t).0..=int_range(t).1).contains(&n);
    types.into_iter().find(fits).unwrap_or("u128")
}

fn kind_name(k: Kind) -> &'static str {
    match k {
        Kind::Int => "an integer",
        Kind::Float => "a float",
        Kind::Num => "a number",
        Kind::Any => "a value",
    }
}

/// Built-in methods that change a collection, and so may start a new entry
/// of a Map.
pub fn changes_in_place(name: &str) -> bool {
    matches!(name, "push" | "push_str" | "insert" | "extend")
}

/// Does this method of a built-in type change its receiver?
pub fn changes_builtin(ty: &str, name: &str) -> bool {
    match ty {
        "Vector" => matches!(
            name,
            "push"
                | "pop"
                | "last_mut"
                | "insert"
                | "remove"
                | "swap"
                | "split_off"
                | "reverse"
                | "sort"
                | "sort_by"
                | "sort_with"
                | "extend"
        ),
        "Map" => matches!(name, "get_mut" | "insert" | "remove"),
        "String" => matches!(name, "push" | "push_str" | "clear"),
        _ => false,
    }
}

/// The memory orderings an atomic operation can name.
pub fn is_ordering(name: &str) -> bool {
    matches!(name, "Relaxed" | "Acquire" | "Release" | "AcqRel" | "SeqCst")
}

/// Is every `from` also a `to`? `usize` has 64 bits, and a float rounds.
fn always_fits(from: &str, to: &str) -> bool {
    let signed = |t: &str| t.starts_with('i');
    let bits = |t: &str| match t {
        "usize" | "isize" => 64,
        "char" => 21,
        "bool" => 1,
        t => t[1..].parse().unwrap_or(0),
    };

    match to {
        "char" => from == "u8",
        _ if !INTS.contains(&to) => true,
        _ if signed(from) => signed(to) && bits(from) <= bits(to),
        _ if signed(to) => bits(from) < bits(to),
        _ => bits(from) <= bits(to),
    }
}

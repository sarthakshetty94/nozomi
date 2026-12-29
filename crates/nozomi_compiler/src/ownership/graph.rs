//! A function of the core as a graph of steps.

use super::threads::{self, Need};
use super::CheckError;
use crate::ast::Span;
use crate::core::*;
use crate::fix::Fix;
use crate::lower::{copier, gives_parts, has_no_arguments, has_text_borrow, source_name};
use crate::rust_crates::{RustFn, RustTy};
use std::collections::{HashMap, HashSet};

/// A variable, or a value that has no name.
pub struct Local {
    /// Its name in the source, unless it has none.
    pub name: Option<String>,
    pub ty: Ty,
    /// Can it hold a borrow?
    pub holds: bool,
    /// Is it moved, and not copied?
    pub moves: bool,
    /// What it is, if it is a function that can't be copied.
    pub function: FnValue,
    /// The header of a borrowed part of a Vector or String.
    pub is_part: bool,
    /// What Rust gets instead of a value whose type is another one there.
    pub is_rust_copy: bool,
    /// Does it have a `drop` that can still use what it holds?
    pub has_drop: bool,
    /// What those use of the borrows that it holds.
    pub drop_uses: Uses,
    /// Is something done with it at its end, also after a panic?
    pub has_end: bool,
    /// It holds what a closure is called with.
    pub given: Option<Given>,
    /// It holds what a function gives. The variables before this one are not that
    /// function's.
    pub result_of: Option<usize>,
    /// It stands for what a function calls a closure with, or holds what it gives
    /// then, if that ends before the function does.
    pub is_brief: bool,
    /// The closure that gives what this holds.
    pub closure: Option<Closure>,
    /// It stands for what a closure owns, or changes if the borrow of it is a `&mut`. That
    /// borrow has to end before the closure is gone, or is called again.
    pub is_env: bool,
}

pub struct Closure {
    pub span: Span,
    /// The `Local::is_env` that stands for what it has.
    env: usize,
    /// Does it give a future, which can borrow what the closure has?
    pub gives_future: bool,
    /// The first thing that it changes.
    pub changes: Option<(Place, Span)>,
}

/// A parameter of a closure that has a name, or that is stored somewhere.
pub struct Given {
    pub number: usize,
    /// Its name in the core.
    pub name: String,
    /// The variables before this one are not the closure's.
    pub first: usize,
    /// What holds the borrows that the closure gives.
    pub result: Option<usize>,
    /// See `core::is_exact`.
    pub is_exact: bool,
    /// What the closure does with the variables around it.
    pub how: How,
    /// What it borrows, if it is a borrow of a value with more of them.
    pub origins: Vec<(usize, Origin)>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Uses {
    Nothing,
    /// Only some, as in a `(Loud, &String)`. See `Act::Uses`.
    Part,
    All,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    Field(String),
    /// An element. Which one isn't known.
    Item,
    /// Through a reference; `true` if it is a `&mut`.
    Deref(bool),
}

/// What a parameter borrows.
#[derive(Clone, Copy, PartialEq)]
pub enum Origin {
    /// The value it leads to, if it is a borrow itself.
    Value,
    /// What the borrows inside its value are of.
    Inside,
    /// What a `&mut` inside its value leads to: `sink.out`.
    Behind,
}

/// A variable, and the way from it: `order.items[_].price`.
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub local: usize,
    pub path: Vec<Step>,
}

impl Local {
    fn unnamed() -> Local {
        Local {
            name: None,
            ty: Ty::Unit,
            holds: true,
            moves: false,
            function: FnValue::default(),
            is_part: false,
            is_rust_copy: false,
            has_drop: false,
            drop_uses: Uses::Part,
            has_end: false,
            given: None,
            result_of: None,
            is_brief: false,
            closure: None,
            is_env: false,
        }
    }
}

impl Place {
    fn of(local: usize) -> Place {
        Place { local, path: Vec::new() }
    }
    fn then(mut self, step: Step) -> Place {
        self.path.push(step);
        self
    }
    pub fn is_behind_reference(&self) -> bool {
        self.references() > 0
    }
    /// How many references the way goes through.
    pub fn references(&self) -> usize {
        self.path.iter().filter(|s| matches!(s, Step::Deref(_))).count()
    }
}

/// What a value holds that comes from another one.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum From {
    /// The same borrows: a copy, or a part of it.
    Same(usize),
    /// The borrows inside what it points to: `pop` of a `&mut Vector<&T>`.
    Inside(usize),
    /// The borrows that this function gives when it is called.
    Result(usize),
}

#[derive(Clone, Debug)]
pub enum Act {
    Read(Place),
    Move(Place),
    /// The whole place gets a new value.
    Write(Place),
    /// `place += …`
    Change(Place),
    Borrow {
        to: usize,
        place: Place,
        mutable: bool,
        carries: bool,
    },
    /// `to` holds the borrows that the value in `place` holds.
    Load {
        to: usize,
        place: Place,
    },
    Hold {
        to: usize,
        from: Vec<From>,
    },
    /// What `into` points to can now also hold these: `names.push name`.
    Store {
        into: usize,
        /// Is it a `&mut`? A Channel keeps things through a `&` too.
        mutable: bool,
        /// Is it behind another `&mut` in there? See `Kept`.
        behind: bool,
        from: Vec<From>,
    },
    /// The same for a place.
    StoreAt {
        into: Place,
        from: usize,
    },
    /// The closure `to` is called with these, as its parameter `param`.
    Give {
        to: usize,
        param: usize,
        from: Vec<From>,
        /// Does it want a closure that takes any borrow, however short?
        is_brief: bool,
    },
    /// This new value has a `drop` that uses all that it holds.
    Uses(usize),
    Use(usize),
    /// Several futures that this function gives are there at the same time.
    Together(usize),
    /// A function is stored. Which of its parameters can its result borrow?
    Stored {
        function: usize,
        lends: Vec<bool>,
    },
    /// Other tasks run here, while these may have a lock.
    Wait(Vec<usize>),
    Start(usize),
    End(usize),
    Return(usize),
    Nothing,
}

pub struct Node {
    /// A borrow that `x.clone` makes, and where that expression ends.
    pub clone_until: Option<usize>,
    /// Is it a step of a closure that is made here? The closure has its own
    /// checks.
    pub is_inside: bool,
    /// Is it the borrow of a function that a call gets a future from?
    pub is_call: bool,
    /// Is it what a closure does with a variable around it?
    pub is_capture: bool,
    /// Is it the borrow of a function that a future calls later?
    pub is_for_later: bool,
    /// Is it the borrow of something that has to stay as it is while the rest of a call, or
    /// its index, is worked out?
    pub lent: Option<Lent>,
    /// What the borrow of a text is for, if that gives parts of it.
    pub part: Option<TextPart>,
    /// What copies the items that `ages.keys` lends.
    pub copy: Option<Fix>,
    pub act: Act,
    pub span: Span,
    pub next: Vec<usize>,
}

/// `text.trim` borrows `text`, and gives a part of it.
#[derive(Clone)]
pub struct TextPart {
    pub kind: PartKind,
    /// All of `text.trim`.
    pub span: Span,
    /// What copies it.
    pub copy: Option<Fix>,
    /// Is it given to a field that is a `&String`?
    pub is_field: bool,
}

#[derive(Clone, Copy, PartialEq)]
pub enum PartKind {
    Bytes,
    One,
    List,
    Option,
    /// The parts that a loop goes through.
    Loop,
    /// They are inside something else.
    Other,
}

#[derive(Clone, Copy)]
pub struct Lent {
    pub to: LentTo,
    /// The last step of that.
    pub until: usize,
}

#[derive(Clone, Copy, PartialEq)]
pub enum LentTo {
    Call,
    Index,
}

/// What a closure uses of a variable around it.
pub struct Capture {
    how: How,
    pub place: Place,
    span: Span,
    /// Does the closure have it, or a copy of it, instead of a borrow?
    is_own: bool,
    /// Can a borrow of it, made in the body, not last longer than a call?
    pub is_short: bool,
}

pub struct Body {
    /// Is it a `fun`, and not the function itself?
    pub is_closure: bool,
    /// `.words`, which has no name for the text.
    pub is_short: bool,
    pub nodes: Vec<Node>,
    /// Nothing, if it isn't a closure.
    pub captures: Vec<Capture>,
}

/// The steps of a function, and of each closure in it.
pub struct Graph {
    pub locals: Vec<Local>,
    /// Is there a `let count = &mut …`?
    pub keeps_mut_borrow: bool,
    /// Is there a variable with `Uses::Part`?
    pub has_mixed: bool,
    /// The function's own is the last one.
    pub bodies: Vec<Body>,
    /// Stand-ins for what the parameters borrow, with the parameter's number.
    pub origins: Vec<(usize, usize, Origin)>,
    /// Errors that need no more than one step to see.
    pub errors: Vec<CheckError>,
}

/// How a function calls the closure that it gets.
struct Calls {
    /// What it gives to each parameter. The last ones all get the same.
    with: Vec<Vec<From>>,
    is_brief: bool,
}

struct Scope {
    locals: Vec<usize>,
    /// Values without a name live until the end of the statement.
    is_statement: bool,
    /// Those that are functions live until the library is done with them.
    is_std: bool,
}

struct Loop {
    head: usize,
    exit: usize,
    scopes: usize,
}

struct Builder<'a> {
    program: &'a Program,
    function: &'a Function,
    /// What is known of `uses`.
    uses: HashMap<Ty, Uses>,
    /// The types of values that a function of the program can change. Its type has
    /// one lifetime for all that is in them.
    changed: HashSet<Ty>,
    lent_types: &'a HashSet<String>,
    locals: Vec<Local>,
    keeps_mut_borrow: bool,
    names: HashMap<String, usize>,
    bodies: Vec<Body>,
    nodes: Vec<Node>,
    /// The step before the next one.
    at: usize,
    scopes: Vec<Scope>,
    loops: Vec<Loop>,
    /// The `Kind::Inline` that a `return` here leaves: its end, and its value.
    inline: Option<(Loop, Option<usize>)>,
    /// The parameters that still have what they hold when the function returns, such
    /// as a `&mut Vector<&String>`. The body of a `Task.scope` has its tasks as a
    /// parameter, and waits for them.
    lasting: Vec<usize>,
    /// The scope of the variable that this is for. A value without a name, made
    /// here, lives as long as it: `let r = &make x`.
    lasts: Option<usize>,
    is_async: bool,
    /// For each step of a chain, what holds the borrows in its items.
    items: HashMap<usize, usize>,
    /// What the next closure is called with, for each parameter. Nothing, if
    /// that isn't known yet.
    given: Option<Calls>,
    /// Is the next closure for a function that isn't written in Nozomi? What
    /// that gives holds all that the closure does.
    is_for_std: bool,
    /// Can it only be called once?
    is_for_one_call: bool,
    /// Indices that were worked out before the place they are in.
    made: HashSet<*const Expr>,
    /// Does it matter where borrows come from that the caller has?
    is_open: bool,
    origins: Vec<(usize, usize, Origin)>,
    errors: Vec<CheckError>,
}

pub fn build(p: &Program, f: &Function) -> Graph {
    build_as(p, f, false)
}
/// With a stand-in for everything that the parameters borrow.
pub fn build_open(p: &Program, f: &Function) -> Graph {
    build_as(p, f, true)
}
fn build_as<'a>(p: &'a Program, f: &'a Function, is_open: bool) -> Graph {
    let mut b = Builder {
        program: p,
        function: f,
        uses: HashMap::new(),
        changed: HashSet::new(),
        lent_types: &p.lent_types,
        locals: Vec::new(),
        keeps_mut_borrow: false,
        names: HashMap::new(),
        bodies: Vec::new(),
        nodes: Vec::new(),
        at: 0,
        scopes: Vec::new(),
        loops: Vec::new(),
        inline: None,
        lasting: Vec::new(),
        lasts: None,
        is_async: f.is_async,
        items: HashMap::new(),
        given: None,
        is_for_std: false,
        is_for_one_call: false,
        made: HashSet::new(),
        is_open,
        origins: Vec::new(),
        errors: Vec::new(),
    };
    b.body(&f.params, &f.body);
    let nodes = std::mem::take(&mut b.nodes);
    b.bodies.push(Body { nodes, captures: Vec::new(), is_closure: false, is_short: false });
    let mut has_mixed = false;

    for l in b.locals.iter_mut().filter(|l| l.drop_uses == Uses::Part && l.has_drop) {
        if b.changed.contains(&l.ty) {
            l.drop_uses = Uses::All;
        }

        has_mixed |= l.drop_uses == Uses::Part;
    }

    Graph {
        has_mixed,
        locals: b.locals,
        keeps_mut_borrow: b.keeps_mut_borrow,
        bodies: b.bodies,
        origins: b.origins,
        errors: b.errors,
    }
}

/// Are the other arguments worked out before `&mut xs`?
pub fn is_early(xs: &[Expr]) -> bool {
    xs.first().is_some_and(is_lent_variable) && !xs[1..].iter().all(is_simple)
}
/// Is it a `&mut` of a variable, or of a part of one? If a call gives the place, as in
/// `ages[name].push 1`, that call comes before the other arguments.
fn is_lent_variable(x: &Expr) -> bool {
    matches!(&x.kind, Kind::RefMut(of) if matches!(root(of).kind, Kind::Local(_)))
}
/// What a place such as `rows[i].cells` starts with.
fn root(place: &Expr) -> &Expr {
    match &place.kind {
        Kind::Field(of, _) | Kind::Index(of, _) | Kind::Deref(of) => root(of),
        _ => place,
    }
}

/// The indices of a place such as `&mut rows[i].cells[j]`, from left to right.
/// They are worked out before the place is borrowed.
pub fn indices(place: &Expr) -> Vec<&Expr> {
    indexed(place).into_iter().map(|(_, index)| index).collect()
}
/// The same, each with the item it is the index of.
pub fn indexed(place: &Expr) -> Vec<(&Expr, &Expr)> {
    match &place.kind {
        Kind::Index(base, index) => {
            let mut found = indexed(base);
            found.push((place, index));
            found
        }
        Kind::Field(base, _) | Kind::Deref(base) | Kind::RefMut(base) => indexed(base),
        _ => Vec::new(),
    }
}

/// Are the arguments worked out before `f`, which changes something, is borrowed?
pub fn is_late(f: &Expr, xs: &[Expr]) -> bool {
    matches!(f.kind, Kind::RefMut(_)) && !xs.iter().all(is_simple)
}

/// Everything else in a call can be worked out after `&mut xs`.
fn is_simple(x: &Expr) -> bool {
    match &x.kind {
        Kind::Int(_) | Kind::Bool(_) | Kind::Char(_) | Kind::Float(_) | Kind::Closure { .. } => true,
        Kind::Copy(p) | Kind::Move(p) => matches!(p.kind, Kind::Local(_)),
        _ => false,
    }
}

/// The arguments that are worked out before the first one, which Rust changes,
/// is borrowed: `set.insert set.len`.
pub fn early_for_rust(f: &RustFn, xs: &[Expr]) -> Vec<usize> {
    let changes = xs.first().is_some_and(|x| is_lent_variable(x) && !f.params[0].is_swapped());
    let is_simple = |x: &Expr, t: &RustTy| {
        matches!(t, RustTy::Fn(..))
            || t.is_swapped()
            || match &x.kind {
                Kind::Int(_) | Kind::Bool(_) | Kind::Char(_) | Kind::Float(_) | Kind::Str(_) => true,
                Kind::Copy(p) | Kind::Move(p) | Kind::Ref(p) => matches!(p.kind, Kind::Local(_) | Kind::Str(_)),
                _ => false,
            }
    };
    (1..xs.len()).filter(|i| changes && !is_simple(&xs[*i], &f.params[*i])).collect()
}

/// Is it a `&mut` of a value? `lower/changing.rs` makes those of functions.
fn is_mut_borrow(ty: &Ty) -> bool {
    matches!(ty, Ty::RefMut(t) if !matches!(**t, Ty::Fn(..)))
}

/// Is it written in the call itself?
fn is_closure(x: &Expr) -> bool {
    match &x.kind {
        Kind::Ref(x) | Kind::RefMut(x) => is_closure(x),
        kind => matches!(kind, Kind::Closure { .. }),
    }
}

impl Builder<'_> {
    // ------------------------------------------------------------- steps

    fn add(&mut self, act: Act, span: &Span) -> usize {
        let (span, next) = (span.clone(), Vec::new());
        self.nodes.push(Node {
            clone_until: None,
            is_inside: false,
            is_call: false,
            is_capture: false,
            is_for_later: false,
            lent: None,
            part: None,
            copy: None,
            act,
            span,
            next,
        });
        self.nodes.len() - 1
    }
    fn then(&mut self, act: Act, span: &Span) {
        let node = self.add(act, span);
        self.go_to(node);
        self.at = node;
    }
    fn go_to(&mut self, node: usize) {
        self.nodes[self.at].next.push(node);
    }
    /// What follows is never reached.
    fn stop(&mut self) {
        self.at = self.add(Act::Nothing, &(0..0));
    }

    fn holds(&self, ty: &Ty) -> bool {
        self.holds_in(ty, &mut Vec::new())
    }
    fn holds_in(&self, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
        match ty {
            Ty::Ref(_) | Ty::RefMut(_) | Ty::Fn(..) | Ty::Stored(_) | Ty::Future(_) | Ty::Tasks(_) => true,
            Ty::Vector(t) | Ty::Option(t) | Ty::Ptr(t, _) => self.holds_in(t, seen),
            Ty::Map(a, b) | Ty::Result(a, b) => self.holds_in(a, seen) || self.holds_in(b, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.holds_in(t, seen)),
            Ty::Named(n, args) if n.starts_with("Rust.") => {
                self.lent_types.contains(n) || args.iter().any(|t| self.holds_in(t, seen))
            }
            Ty::Named(..) if !seen.contains(ty) => {
                seen.push(ty.clone());
                self.fields(ty).iter().any(|f| self.holds_in(&f.ty, seen))
            }
            _ => false,
        }
    }

    /// Is there a guard of a `Mutex` in this type?
    fn has_lock(&self, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
        match ty {
            Ty::Vector(t) | Ty::Option(t) => self.has_lock(t, seen),
            Ty::Map(a, b) | Ty::Result(a, b) => self.has_lock(a, seen) || self.has_lock(b, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.has_lock(t, seen)),
            Ty::Named(n, _) if n == "Mutex.Guard" => true,
            Ty::Named(..) if !seen.contains(ty) => {
                seen.push(ty.clone());
                self.fields(ty).iter().any(|f| self.has_lock(&f.ty, seen))
            }
            _ => false,
        }
    }

    /// Can something of this type spawn tasks?
    fn spawns(&self, ty: &Ty) -> bool {
        self.spawns_in(ty, &mut Vec::new())
    }
    fn spawns_in(&self, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
        match ty.strip() {
            Ty::Tasks(_) => true,
            Ty::Vector(t) | Ty::Option(t) => self.spawns_in(t, seen),
            Ty::Map(a, b) | Ty::Result(a, b) => self.spawns_in(a, seen) || self.spawns_in(b, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.spawns_in(t, seen)),
            ty @ Ty::Named(..) if !seen.contains(ty) => {
                seen.push(ty.clone());
                self.fields(ty).iter().any(|f| self.spawns_in(&f.ty, seen))
            }
            _ => false,
        }
    }

    /// Does using a value of this type as a whole move it?
    fn is_moved(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Str | Ty::Vector(_) | Ty::Map(..) | Ty::RefMut(_) | Ty::Error | Ty::Atomic(_) => true,
            Ty::Stored(_) | Ty::Future(_) | Ty::Tasks(_) => true,
            Ty::Option(t) => self.is_moved(t),
            Ty::Result(a, b) => self.is_moved(a) || self.is_moved(b),
            Ty::Tuple(ts) => ts.iter().any(|t| self.is_moved(t)),
            Ty::Named(..) => self.program.types.get(ty).is_some_and(|t| !t.copy),
            _ => false,
        }
    }
    fn fields(&self, ty: &Ty) -> Vec<&Field> {
        match self.program.types.get(ty).map(|t| &t.kind) {
            Some(TypeKind::Struct(fields)) => fields.iter().collect(),
            Some(TypeKind::Enum(variants)) => variants.iter().flat_map(|v| &v.fields).collect(),
            None => self.program.kept_in(ty),
        }
    }
    /// Can the end of such a value use what it holds? The end of a Vector of
    /// borrows doesn't.
    fn drop_uses(&self, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
        match ty {
            Ty::Stored(_) | Ty::Future(_) => true,
            Ty::Vector(t) | Ty::Option(t) => self.drop_uses(t, seen),
            Ty::Map(a, b) | Ty::Result(a, b) => self.drop_uses(a, seen) || self.drop_uses(b, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.drop_uses(t, seen)),
            Ty::Named(..) if !seen.contains(ty) => {
                seen.push(ty.clone());
                let has_own = self.program.types.get(ty).is_some_and(|t| t.drop.is_some());
                has_own && self.holds(ty) || self.fields(ty).iter().any(|f| self.drop_uses(&f.ty, seen))
            }
            _ => false,
        }
    }
    /// To `rustc`, the parts of a tuple hold their borrows apart.
    fn drop_uses_all(&self, ty: &Ty) -> bool {
        let each = |t: &Ty| !self.holds(t) || self.drop_uses_all(t);

        match ty {
            Ty::Stored(_) | Ty::Future(_) => true,
            Ty::Vector(t) | Ty::Option(t) => each(t),
            Ty::Map(..) => self.drop_uses(ty, &mut Vec::new()),
            Ty::Result(a, b) => each(a) && each(b),
            Ty::Tuple(ts) => ts.iter().all(each),
            Ty::Named(_, args) => {
                let has_own = self.program.types.get(ty).is_some_and(|t| t.drop.is_some());
                has_own || self.drop_uses(ty, &mut Vec::new()) && args.iter().all(each)
            }
            _ => false,
        }
    }
    fn uses(&mut self, ty: &Ty) -> Uses {
        if let Some(known) = self.uses.get(ty) {
            return *known;
        }

        let uses = match self.holds(ty) {
            true if self.drop_uses_all(ty) => Uses::All,
            true if self.drop_uses(ty, &mut Vec::new()) => Uses::Part,
            _ => Uses::Nothing,
        };

        self.uses.insert(ty.clone(), uses);
        uses
    }
    fn has_end(&self, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
        match ty {
            Ty::Stored(_) | Ty::Str | Ty::Vector(_) | Ty::Map(..) | Ty::Error => true,
            Ty::Option(t) => self.has_end(t, seen),
            Ty::Result(a, b) => self.has_end(a, seen) || self.has_end(b, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.has_end(t, seen)),
            Ty::Named(..) if !seen.contains(ty) => {
                seen.push(ty.clone());
                let has_own = self.program.types.get(ty).is_some_and(|t| t.drop.is_some());
                has_own || self.fields(ty).iter().any(|f| f.boxed || self.has_end(&f.ty, seen))
            }
            _ => false,
        }
    }
    /// The type of what is in a place, if it's a variable or a field.
    fn type_of(&self, place: &Place) -> Option<Ty> {
        let mut ty = self.locals[place.local].ty.clone();

        for step in &place.path {
            let Step::Field(name) = step else { return None };
            ty = self.field_of(&ty, name)?;
        }

        Some(ty)
    }
    /// The type of the last part on the way to a place that is known.
    fn type_within(&self, place: &Place) -> Ty {
        let mut ty = self.locals[place.local].ty.clone();

        for step in &place.path {
            let part = match (step, &ty) {
                (Step::Deref(_), Ty::Ref(t) | Ty::RefMut(t)) => Some((**t).clone()),
                (Step::Field(name), ty) => self.field_of(ty, name),
                _ => None,
            };
            let Some(part) = part else { break };
            ty = part;
        }

        ty
    }
    fn field_of(&self, ty: &Ty, name: &str) -> Option<Ty> {
        if let Ty::Tuple(ts) = ty {
            return ts.get(name.parse::<usize>().ok()?).cloned();
        }

        match &self.program.types.get(ty)?.kind {
            TypeKind::Struct(fields) => fields.iter().find(|f| f.name == *name).map(|f| f.ty.clone()),
            TypeKind::Enum(_) => None,
        }
    }

    // ------------------------------------------------------------- variables

    fn local(&mut self, name: Option<String>, ty: &Ty) -> usize {
        let holds = self.holds(ty);
        let moves = self.is_moved(ty);
        let has_drop = self.drop_uses(ty, &mut Vec::new());
        let drop_uses = self.uses(ty);
        let has_end = self.is_async || self.has_end(ty, &mut Vec::new());
        let ty = ty.clone();
        self.locals.push(Local { name, ty, holds, moves, has_drop, drop_uses, has_end, ..Local::unnamed() });
        self.locals.len() - 1
    }
    fn declare(&mut self, name: &str, ty: &Ty, span: &Span) -> usize {
        let local = self.local(source_name(name).map(String::from), ty);

        if let Some(function) = self.function.functions.get(name) {
            self.locals[local].moves |= function.is_moved();
            self.locals[local].function = function.clone();
        }

        self.names.insert(name.to_string(), local);
        self.scopes.last_mut().unwrap().locals.push(local);
        self.then(Act::Start(local), span);
        local
    }
    fn unnamed(&mut self) -> usize {
        self.locals.push(Local::unnamed());
        self.locals.len() - 1
    }
    /// A value that holds borrows for a while, and has no place of its own.
    fn held(&mut self, from: Vec<From>, span: &Span) -> usize {
        let to = self.unnamed();
        self.then(Act::Hold { to, from }, span);
        to
    }
    /// A place for a value that has no name.
    fn temporary(&mut self, value: Option<usize>, ty: &Ty, span: &Span, lasts: Option<usize>) -> usize {
        let local = self.local(None, ty);
        let statement = self.scopes.iter().rposition(|s| s.is_statement);
        let scope = lasts.or(statement).expect("a statement has a scope");
        self.scopes[scope].locals.push(local);
        self.then(Act::Start(local), span);

        if let Some(value) = value {
            self.locals[local].holds = true;
            self.then(Act::Hold { to: local, from: vec![From::Same(value)] }, span);
        }

        local
    }

    fn scope<T>(&mut self, is_statement: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scope_as(Scope { locals: Vec::new(), is_statement, is_std: false }, f)
    }
    fn scope_as<T>(&mut self, scope: Scope, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(scope);
        let value = f(self);
        let scope = self.scopes.pop().unwrap();
        self.end(&scope.locals);
        value
    }
    /// The scope that a `let` here puts its names in.
    fn scope_of_names(&self) -> Option<usize> {
        self.scopes.iter().rposition(|s| !s.is_statement)
    }
    fn end(&mut self, locals: &[usize]) {
        for &local in locals.iter().rev() {
            self.then(Act::End(local), &(0..0));
        }
    }
    /// A jump ends the scopes it leaves.
    fn leave(&mut self, scopes: usize) {
        let left: Vec<usize> = self.scopes[scopes..].iter().flat_map(|s| s.locals.clone()).collect();
        self.end(&left);
    }

    // ------------------------------------------------------------- functions

    /// Gives what its parameters borrow, as in `origins`.
    fn body(&mut self, params: &[(String, Ty)], body: &Expr) -> Vec<(usize, usize, Origin)> {
        self.at = self.add(Act::Nothing, &body.span);
        self.scopes.push(Scope { locals: Vec::new(), is_statement: false, is_std: false });
        let is_open = std::mem::take(&mut self.is_open);
        let before = self.origins.len();

        for (i, (name, ty)) in params.iter().enumerate() {
            let local = self.declare(name, ty, &body.span);

            if self.holds(ty) {
                self.then(Act::Hold { to: local, from: vec![] }, &body.span);
            }

            let is_kept = matches!(ty, Ty::Ref(of) | Ty::RefMut(of) if self.holds(of));

            if is_kept || self.spawns(ty) {
                self.lasting.push(local);
            }

            // A copy of a shared borrow leads to the same value.
            if is_open && self.holds(ty) || is_kept {
                self.origin(i, local, ty, &body.span);
            }
        }

        let origins = self.origins[before..].to_vec();

        let result = self.tail(body);
        self.use_lasting();
        self.give_back(result, &last(body).span);
        self.then(Act::Nothing, &body.span);
        self.scopes.pop();
        origins
    }
    /// Lets a parameter start with a borrow of something outside.
    fn origin(&mut self, i: usize, param: usize, ty: &Ty, span: &Span) {
        let has_behind = !matches!(ty, Ty::Ref(_)) && param_has_behind(self.program, ty);
        let mut outside = |origin| {
            let to = self.unnamed();
            self.origins.push((to, i, origin));
            to
        };
        let (value, inside) = (outside(Origin::Value), outside(Origin::Inside));
        let behind = has_behind.then(|| outside(Origin::Behind));
        self.locals[inside].result_of = matches!(ty.strip(), Ty::Fn(..)).then_some(0);
        let mut borrow = |to, of, mutable| {
            self.then(Act::Borrow { to, place: Place::of(of), mutable, carries: true }, span);
        };
        borrow(inside, inside, false);

        if let Some(behind) = behind {
            borrow(behind, behind, false);
            borrow(if let Ty::RefMut(_) = ty { value } else { param }, behind, true);
        }

        match ty {
            Ty::Ref(_) | Ty::RefMut(_) => {
                borrow(value, inside, false);
                borrow(param, value, matches!(ty, Ty::RefMut(_)));
            }
            _ => borrow(param, inside, false),
        }
    }
    fn use_lasting(&mut self) {
        for local in self.lasting.clone() {
            self.then(Act::Use(local), &(0..0));
        }
    }
    fn give_back(&mut self, result: Option<usize>, span: &Span) {
        if let Some(result) = result {
            self.then(Act::Return(result), span);
        }
    }

    /// A value whose temporaries end with it, before the variables around it.
    fn tail(&mut self, e: &Expr) -> Option<usize> {
        if self.lasts.is_some() {
            return self.value(e);
        }

        self.scope(true, |b| b.value(e))
    }

    /// The step for `e`'s value, and what holds its borrows, if it can have
    /// any.
    fn value(&mut self, e: &Expr) -> Option<usize> {
        let value = self.steps(e);

        if let Some(local) = value.filter(|v| self.locals[*v].ty == Ty::Unit) {
            self.locals[local].drop_uses = self.uses(&e.ty);
        }

        value
    }
    /// A new value, of which Rust only knows that it holds all of these.
    fn made(&mut self, from: Vec<From>, ty: &Ty, span: &Span) -> usize {
        let to = self.held(from, span);

        if self.uses(ty) != Uses::Nothing {
            self.then(Act::Uses(to), span);
        }

        to
    }
    fn steps(&mut self, e: &Expr) -> Option<usize> {
        let lasts = std::mem::take(&mut self.lasts);
        let span = &e.span;

        match &e.kind {
            Kind::Unit
            | Kind::Bool(_)
            | Kind::Int(_)
            | Kind::Float(_)
            | Kind::Char(_)
            | Kind::Str(_)
            | Kind::Limit(_)
            | Kind::Ordering(_) => None,
            Kind::Local(_) | Kind::Field(..) | Kind::Index(..) | Kind::Deref(_) => {
                let place = self.place(e);
                self.read(place, &e.ty, span)
            }
            // `fun` values that only borrow can be used again after a move.
            Kind::Copy(p) | Kind::Move(p) if matches!(p.ty, Ty::Fn(..)) && !self.is_moved_function(p) => self.value(p),
            Kind::Copy(p) if !matches!(p.ty, Ty::Fn(..)) => self.value(p),
            Kind::Copy(p) | Kind::Move(p) => {
                let place = self.place(p);
                let value = self.holds(&p.ty).then(|| self.load(place.clone(), span));
                self.then(Act::Move(place), span);
                value
            }
            Kind::Ref(p) if matches!(p.kind, Kind::Str(_)) => Some(self.held(vec![], span)),
            // It is a borrow of what the part is in, and needs nothing that ends here.
            Kind::Ref(p) if is_part(p) => self.value(p),
            Kind::Ref(p) => Some(self.borrow(p, false, lasts, span)),
            Kind::RefMut(p) => Some(self.borrow(p, true, lasts, span)),
            Kind::Arith(_, a, b, _) | Kind::Compare(_, a, b) | Kind::Range(a, b, _) => {
                let values = [self.value(a), self.value(b)];
                self.use_all(&values, span);
                None
            }
            Kind::And(a, b) | Kind::Or(a, b) => {
                self.tail(a);
                let short = self.at;
                self.tail(b);
                self.join(&[short, self.at]);
                None
            }
            Kind::Not(a) | Kind::Neg(a) => self.value(a),
            Kind::Call(name, xs) => self.call(name, xs, e),
            Kind::CallValue(f, xs) => self.scope(false, |b| b.call_value(f, xs, e)),
            Kind::Std("function.store", xs) => {
                let first = self.nodes.len();
                let value = self.parts(xs.iter(), e, lasts)?;

                let lends = match xs[0].ty.strip() {
                    Ty::Fn(params, _) => params.iter().map(|t| lends(self.program, t)).collect(),
                    _ => vec![],
                };

                if let Ty::Fn(params, _) = xs[0].ty.strip() {
                    if params.iter().any(|t| param_has_behind(self.program, t)) {
                        let message = "`nozomi build` can't compile a stored function that gets a `&mut` to borrows \
                                       inside another value yet";
                        let runs = !self.program.crates.is_used();
                        let help = runs.then(|| "`nozomi run` can still run this program".to_string());
                        self.errors.push(CheckError { help, ..CheckError::new("unsupported", span, message) });
                    }
                }

                self.then(Act::Stored { function: value, lends }, span);

                // It can be called as long as it is stored.
                for node in &mut self.nodes[first..] {
                    node.is_for_later |= matches!(node.act, Act::Borrow { .. });
                }

                Some(value)
            }
            // The index of a place that a value goes into later.
            Kind::Std("index.first", xs) => {
                let Kind::Ref(of) = &xs[0].kind else { unreachable!("a borrow") };
                let place = self.place(of);
                self.index(&place, &xs[1], &of.span);
                None
            }
            Kind::Std(name, xs) => self.std(name, xs, e),
            Kind::Closure { params, body, moves } => Some(self.closure(params, body, *moves, false, span)),
            Kind::Await(x) => {
                let result = match &x.kind {
                    Kind::Call(name, xs) => self.call(name, xs, e),
                    _ => {
                        let value = self.value(x);
                        self.use_all(&[value], span);
                        let from = value.map(From::Same).into_iter().collect();
                        self.holds(&e.ty).then(|| self.held(from, span))
                    }
                };

                let all = self.scopes.iter().flat_map(|s| &s.locals).copied();
                let locks: Vec<usize> = all.filter(|l| self.has_lock(&self.locals[*l].ty, &mut Vec::new())).collect();

                if !locks.is_empty() {
                    self.then(Act::Wait(locks), span);
                }

                result
            }
            Kind::Scope(name, body) => {
                let Ty::Future(result) = &e.ty else { unreachable!() };
                let error = if let Ty::Result(_, e) = &**result { e.clone() } else { Box::new(Ty::Unit) };
                Some(self.closure(&[(name.clone(), Ty::Tasks(error))], body, false, true, span))
            }
            Kind::Keeping(values, _) => self.parts(values.iter().map(|v| &v.1), e, None),
            Kind::Tuple(xs) | Kind::Variant(_, xs) => self.parts(xs.iter(), e, lasts),
            Kind::Vector(xs) => self.parts(xs.iter(), e, None),
            Kind::Struct(fields) => {
                let first = self.nodes.len();
                let value = self.parts(fields.iter().map(|f| &f.1), e, lasts);
                let is_text = |span: &Span| fields.iter().any(|(_, x)| x.span == *span && x.ty == Ty::Str.by_ref());

                for part in self.nodes[first..].iter_mut().filter_map(|n| n.part.as_mut()) {
                    part.is_field |= is_text(&part.span);
                }

                value
            }
            Kind::Update(base, fields) => self.parts([&**base].into_iter().chain(fields.iter().map(|f| &f.1)), e, None),
            Kind::Format(parts) => {
                self.holes(parts, span);
                None
            }
            Kind::If(c, t, f) => {
                self.tail(c);
                let test = self.at;
                let result = self.result(&e.ty);
                self.lasts = lasts;
                let value = self.tail(t);
                self.hold_result(result, value, span);
                let then = self.at;
                self.at = test;

                if let Some(f) = f {
                    self.lasts = lasts;
                    let value = self.tail(f);
                    self.hold_result(result, value, span);
                }

                self.lasts = None;
                self.join(&[then, self.at]);
                result
            }
            Kind::Match(subject, arms) => self.scope(false, |b| b.arms(subject, arms, e, lasts)),
            Kind::Block(stmts, tail) => self.scope(false, |b| {
                for s in stmts {
                    b.stmt(s);
                }

                b.lasts = lasts;
                let value = tail.as_ref().and_then(|t| b.tail(t));
                b.lasts = None;
                value
            }),
            Kind::Return(x) => {
                let value = self.tail(x);

                if let Some((end, result)) = &self.inline {
                    let (scopes, exit, result) = (end.scopes, end.exit, *result);
                    self.hold_result(result, value, span);
                    self.leave(scopes);
                    self.go_to(exit);
                    self.stop();
                    return None;
                }

                if !self.lasting.is_empty() {
                    // What they hold has to be there after this.
                    self.leave(1);
                    self.use_lasting();
                }

                self.give_back(value, &last(x).span);
                self.stop();
                None
            }
            Kind::Break | Kind::Continue => {
                let around = self.loops.last().expect("a loop");
                let (scopes, to) =
                    (around.scopes, if matches!(e.kind, Kind::Break) { around.exit } else { around.head });
                self.leave(scopes);
                self.go_to(to);
                self.stop();
                None
            }
            Kind::Inline(body) => {
                let exit = self.add(Act::Nothing, &(0..0));
                let result = self.result(&e.ty);
                let end = Loop { head: exit, exit, scopes: self.scopes.len() };
                let outer = self.inline.replace((end, result));
                self.scope(false, |b| {
                    let value = b.tail(body);
                    b.hold_result(result, value, span);
                });
                self.inline = outer;
                self.go_to(exit);
                self.at = exit;
                result
            }
            Kind::Dyn(x) => self.value(x),
            Kind::Todo | Kind::Dispatch(..) => {
                self.stop();
                None
            }
            Kind::Rust(f, xs) => {
                let early = early_for_rust(f, xs);
                let mut values: Vec<_> = xs.iter().map(|_| None).collect();
                let late = (0..xs.len()).filter(|i| !early.contains(i));

                let lent = (!early.is_empty()).then(|| self.lend_place(&xs[0]));

                for &i in &early {
                    values[i] = self.value_for_rust(f, i, &xs[i]);
                }

                if let Some(lent) = lent {
                    self.lent_until_here(lent, LentTo::Call);
                }

                for i in late {
                    values[i] = self.value_for_rust(f, i, &xs[i]);
                }

                self.use_all(&values, span);
                let is_held = self.holds(&e.ty);
                // Rust makes a list of its own kind of text, for one.
                let is_copied =
                    |i: usize| f.params.get(i).is_some_and(|t| t.is_lent_as_copy(xs.get(i).map(|x| x.ty.strip())));
                let kept = f.keeps.iter().map(|k| (k.1, k.2));
                let used = f.lends.iter().copied().filter(|_| is_held).chain(kept);
                let copied: HashSet<usize> = used.filter(|&(i, inside)| !inside && is_copied(i)).map(|u| u.0).collect();
                let mut copies = HashMap::new();

                for (i, x) in xs.iter().enumerate().filter(|(i, _)| copied.contains(i)) {
                    let local = self.temporary(None, x.ty.strip(), &x.span, None);
                    self.locals[local].is_rust_copy = true;
                    copies.insert(i, self.borrow_local(local, &x.span));
                }

                // The `&str`s of a `&[&str]` can be those of the Vector itself.
                let has_inside: Vec<bool> = xs.iter().map(|x| self.holds(x.ty.strip())).collect();
                let lent = |i: usize, inside: bool| {
                    let v = (*values.get(i)?)?;

                    match copies.get(&i) {
                        Some(copy) if !inside => Some(From::Same(*copy)),
                        _ if inside && has_inside[i] => Some(From::Inside(v)),
                        _ => Some(From::Same(v)),
                    }
                };

                for &(into, from, inside) in &f.keeps {
                    let holds = matches!(&xs[into].ty, Ty::RefMut(t) if self.holds(t));

                    if let (true, Some(into), Some(from)) = (holds, values[into], lent(from, inside)) {
                        self.then(Act::Store { into, mutable: true, behind: false, from: vec![from] }, span);
                    }
                }

                let from = f.lends.iter().filter_map(|&(i, inside)| lent(i, inside)).collect();
                is_held.then(|| self.held(from, span))
            }
            Kind::FromRust(_, x) => {
                let v = self.value(x);
                self.holds(&e.ty).then(|| self.held(v.into_iter().map(From::Same).collect(), span))
            }
            Kind::InRust { name, place, body, .. } => self.scope(false, |b| {
                let there = b.value(place);
                b.declare(name, &Ty::Unit, span);
                let value = b.value(body);
                b.use_all(&[there], span);
                value
            }),
            Kind::Each(_, x) => {
                let v = self.value(x);
                self.holds(&e.ty).then(|| self.held(v.into_iter().map(From::Same).collect(), span))
            }
        }
    }

    /// Read a place that stays as it is.
    fn read(&mut self, place: Place, ty: &Ty, span: &Span) -> Option<usize> {
        self.then(Act::Read(place.clone()), span);
        self.holds(ty).then(|| self.load(place, span))
    }
    /// Is it a variable with a function that can't be copied?
    fn is_moved_function(&self, e: &Expr) -> bool {
        matches!(&e.kind, Kind::Local(name) if self.names.get(name).is_some_and(|&l| self.locals[l].moves))
    }
    fn load(&mut self, place: Place, span: &Span) -> usize {
        let to = self.held(vec![], span);
        self.then(Act::Load { to, place }, span);
        to
    }

    fn place(&mut self, e: &Expr) -> Place {
        match &e.kind {
            Kind::Local(name) => match self.names.get(name) {
                Some(&local) => Place::of(local),
                None => Place::of(self.held(vec![], &e.span)),
            },
            Kind::Field(b, name) => self.place(b).then(Step::Field(name.clone())),
            Kind::Index(b, i) => {
                self.lasts = None;
                let place = self.place(b);

                if !self.made.contains(&std::ptr::from_ref(&**i)) {
                    self.index(&place, i, &b.span);
                }

                place.then(Step::Item)
            }
            Kind::Deref(b) => self.place(b).then(Step::Deref(matches!(b.ty, Ty::RefMut(_)))),
            _ => {
                let lasts = self.lasts;
                let value = self.value(e);
                let local = self.temporary(value, &e.ty, &e.span, lasts);
                self.locals[local].is_part = is_part(e);
                Place::of(local)
            }
        }
    }

    /// The index of an item in `place`, which has to stay as it is until then.
    fn index(&mut self, place: &Place, index: &Expr, span: &Span) {
        if is_simple(index) {
            self.value(index);
            return;
        }

        let lent = self.lend(place.clone(), span);
        self.value(index);
        self.lent_until_here(lent, LentTo::Index);
    }
    /// Lets nothing change this place until `lent_until_here`. Reading it is fine.
    fn lend(&mut self, place: Place, span: &Span) -> usize {
        let to = self.held(vec![], span);
        self.then(Act::Borrow { to, place, mutable: false, carries: false }, span);
        self.at
    }
    fn lent_until_here(&mut self, lent: usize, to: LentTo) {
        let Act::Borrow { to: holder, .. } = self.nodes[lent].act else { unreachable!() };
        let changes = |act: &Act| match act {
            Act::Move(_) | Act::Write(_) | Act::Change(_) => true,
            Act::Borrow { mutable, .. } => *mutable,
            _ => false,
        };

        if !self.nodes[lent + 1..].iter().any(|n| changes(&n.act)) {
            // It could only clash with an older `&mut`, and that only reads here.
            self.nodes[lent].act = Act::Nothing;
            return;
        }

        self.then(Act::Use(holder), &self.nodes[lent].span.clone());
        self.nodes[lent].lent = Some(Lent { to, until: self.at });
    }

    fn borrow(&mut self, p: &Expr, mutable: bool, lasts: Option<usize>, span: &Span) -> usize {
        self.lasts = lasts;
        let place = self.place(p);
        self.lasts = None;
        let to = self.held(vec![], span);
        let carries = self.holds(&p.ty) || is_part(p);
        self.then(Act::Borrow { to, place, mutable, carries }, span);
        to
    }

    fn use_all(&mut self, values: &[Option<usize>], span: &Span) {
        for value in values.iter().flatten() {
            self.then(Act::Use(*value), span);
        }
    }

    /// The parts of a new value, which holds what they hold.
    fn parts<'e>(&mut self, xs: impl Iterator<Item = &'e Expr>, e: &Expr, lasts: Option<usize>) -> Option<usize> {
        let mut values = Vec::new();

        for x in xs {
            self.keeps_mut_borrow |= is_mut_borrow(&x.ty);
            self.lasts = lasts;
            values.push(self.value(x));
        }

        self.lasts = None;
        let from = values.into_iter().flatten().map(From::Same).collect();
        // The parts of a tuple stay apart, and those of a type of the program don't.
        let is_one = self.uses(&e.ty) == Uses::All;
        self.holds(&e.ty).then(|| if is_one { self.made(from, &e.ty, &e.span) } else { self.held(from, &e.span) })
    }

    fn holes(&mut self, parts: &[Part], span: &Span) {
        for part in parts {
            if let Part::Hole(x, _) = part {
                self.scope(true, |b| {
                    let value = b.value(x);
                    b.use_all(&[value], span);
                });
            }
        }
    }

    // ------------------------------------------------------------- calls

    /// Arguments, in the order that `rust.rs` works them out.
    fn arguments(&mut self, name: &str, xs: &[Expr]) -> Vec<Option<usize>> {
        // `replace` has an order of its own: the new value comes before the place.
        let is_replace = name == "replace";

        if !is_early(xs) {
            let mut values = Vec::new();
            let split = self.program.fns.get(name).map_or(0, |f| f.split);
            let own = &xs[xs.len() - split..];
            let lent: Vec<usize> = own.iter().map(|x| self.lend_place(x)).collect();
            let mut borrows = Vec::new();

            for (i, x) in xs.iter().enumerate() {
                if i == xs.len() - split {
                    lent.iter().for_each(|&l| self.lent_until_here(l, LentTo::Call));
                }

                let first = self.nodes.len();
                self.given = is_closure(x).then(|| self.given_by(name, i, xs, &values));
                self.is_for_std = is_closure(x) && self.program.fns.get(name).is_none();
                self.is_for_one_call = is_closure(x) && is_called_once(name);
                let mut value = self.value(x);

                if is_closure(x) && self.is_kept(name, i) {
                    // It is gone after the statement, and what borrows it isn't.
                    let local = self.temporary(value, &x.ty, &x.span, None);
                    value = Some(self.borrow_local(local, &x.span));
                }

                values.push(value);

                if is_mut_borrow(&x.ty) {
                    let is_borrow = |i: &usize| matches!(self.nodes[*i].act, Act::Borrow { mutable: true, .. });
                    borrows.extend((first..self.nodes.len()).filter(is_borrow));
                }
            }

            // They are there until the last argument is worked out.
            for b in borrows {
                self.nodes[b].lent = Some(Lent { to: LentTo::Call, until: self.at });
            }

            return values;
        }

        let lent = self.lend_place(&xs[0]);
        let mut values = self.early_arguments(&xs[1..]);

        if is_replace || !is_mut_borrow(&xs[0].ty) {
            self.nodes[lent].act = Act::Nothing;
        } else {
            self.lent_until_here(lent, LentTo::Call);
        }

        values.insert(0, self.value(&xs[0]));
        values
    }
    /// Works out where a borrowed argument leads. It is borrowed only after the others, which
    /// can still read what is there: `xs.push xs.len`.
    fn lend_place(&mut self, x: &Expr) -> usize {
        let (Kind::RefMut(of) | Kind::Ref(of)) = &x.kind else { unreachable!("a borrow") };
        let place = self.place(of);
        self.made.extend(indices(of).into_iter().map(std::ptr::from_ref));
        self.lend(place, &x.span)
    }
    /// Does this function keep the parameter, or return a borrow of it?
    fn is_kept(&self, name: &str, i: usize) -> bool {
        let Some(f) = self.program.fns.get(name) else { return false };
        let returned = f.lending.returned.contains(&(i, false));
        returned || f.lending.kept.iter().any(|k| (k.from, k.inside) == (i, false))
    }
    /// Arguments that get a name of their own before the call.
    fn early_arguments(&mut self, xs: &[Expr]) -> Vec<Option<usize>> {
        let mut values = Vec::new();

        for x in xs {
            self.lasts = self.scope_of_names();
            let value = self.scope(true, |b| b.value(x));
            self.lasts = None;
            values.push(value);
        }

        values
    }

    /// What a call with these arguments gives to the closure `xs[i]`.
    fn given_by(&mut self, name: &str, i: usize, xs: &[Expr], values: &[Option<usize>]) -> Calls {
        let f = self.program.fns.get(name).filter(|f| f.lending.given.is_some());

        let mut all: Vec<From> = match f {
            // The type parameters can stand for borrows too.
            Some(f) if f.generics.is_empty() => vec![],
            _ => self.not_functions(xs, values).into_iter().map(|(x, v)| self.items_of(x, v)).collect(),
        };

        let mut is_brief = f.is_none();

        if let Some(f) = f {
            let given = f.lending.given.iter().flatten().filter(|g| g.0 == i);
            all.extend(given.filter_map(|&(_, from, inside)| lent(f, values, from, inside)));

            if f.lending.brief.contains(&i) {
                is_brief = true;
                let brief = self.unnamed();
                self.locals[brief].is_brief = true;
                let act = Act::Borrow { to: brief, place: Place::of(brief), mutable: false, carries: false };
                self.then(act, &xs[i].span);
                all.push(From::Same(brief));
            }
        }

        let with = match (name, values) {
            // It makes the borrow itself.
            ("steps.next", _) => vec![],
            ("items.fold", [Some(items), _]) => vec![all, vec![self.items_of(&xs[0], *items)]],
            _ => vec![all],
        };

        Calls { with, is_brief }
    }
    /// The borrows in the items of `x`: each one of a `&Vector<&String>` can last
    /// longer than the Vector.
    fn items_of(&self, x: &Expr, value: usize) -> From {
        let is_borrow = |t: &Ty| matches!(t, Ty::Ref(_) | Ty::RefMut(_));

        match (self.items.get(&value), &x.ty) {
            (Some(items), _) => From::Same(*items),
            (_, Ty::Ref(of) | Ty::RefMut(of)) => match &**of {
                Ty::Vector(t) | Ty::Option(t) if is_borrow(t) => From::Inside(value),
                Ty::Named(_, args) if args.iter().any(is_borrow) => From::Inside(value),
                _ => From::Same(value),
            },
            _ => From::Same(value),
        }
    }
    /// The same for a function that isn't written in the call itself.
    fn give_functions(&mut self, name: &str, xs: &[Expr], values: &[Option<usize>], span: &Span) {
        for (i, (x, value)) in xs.iter().zip(values).enumerate() {
            let (Ty::Fn(params, _), Some(to)) = (x.ty.strip(), *value) else { continue };

            if is_closure(x) && !is_early(xs) {
                // It had that when it was made.
                continue;
            }

            let Calls { with, is_brief } = self.given_by(name, i, xs, values);

            for (param, _) in params.iter().enumerate() {
                if let Some(from) = with.get(param).or(with.last()) {
                    self.then(Act::Give { to, param, from: from.clone(), is_brief }, span);
                }
            }
        }
    }

    fn call_value(&mut self, f: &Expr, xs: &[Expr], e: &Expr) -> Option<usize> {
        let span = &e.span;
        // `f (f 1)`: it borrows the function that it changes only after that.
        let is_late = is_late(f, xs);
        let early = is_late.then(|| self.early_arguments(xs));
        let is_future = matches!(e.ty, Ty::Future(_));
        let stored = matches!(f.ty.strip(), Ty::Stored(_));

        let f = if stored {
            Some(self.borrow(f, self.program.changing_stored.contains(f.ty.strip()), None, &f.span))
        } else if is_future {
            Some(self.called(f))
        } else {
            self.value(f)
        };

        let values = early.unwrap_or_else(|| xs.iter().map(|x| self.value(x)).collect());
        self.use_all(&values, span);
        self.use_all(&[f], span);

        // A stored function can't keep an argument. What it gives holds borrows of those,
        // or of what it captures if there are none.
        if stored {
            let lent = |(x, v): (&Expr, &Option<usize>)| v.filter(|_| lends(self.program, &x.ty)).map(From::Same);
            let mut from: Vec<From> = xs.iter().zip(&values).filter_map(lent).collect();

            if !xs.iter().any(|x| lends(self.program, &x.ty)) {
                from.extend(f.map(From::Inside));
            }

            return self.holds(&e.ty).then(|| self.made(from, &e.ty, span));
        }

        for (param, value) in values.iter().enumerate() {
            if let (Some(to), Some(value)) = (f, value) {
                let from = vec![From::Same(*value)];
                self.then(Act::Give { to, param, from, is_brief: false }, span);
            }
        }

        let mut same: Vec<_> = self.not_functions(xs, &values).into_iter().map(|v| From::Same(v.1)).collect();

        if is_future {
            // It runs later, with all that it is given.
            same.extend(values.iter().flatten().map(|v| From::Same(*v)));
        }

        same.extend(f.map(From::Result));
        self.holds(&e.ty).then(|| self.made(same, &e.ty, span))
    }
    /// A borrow of the function that gives a future, which can need it as long as that.
    fn called(&mut self, f: &Expr) -> usize {
        let to = match &f.kind {
            Kind::RefMut(p) => self.borrow(p, true, None, &f.span),
            Kind::Copy(p) | Kind::Move(p) if self.is_moved_function(p) => {
                // The call is all that it is for.
                let value = self.value(f);
                let here = Some(self.scopes.len() - 1);
                let local = self.temporary(value, &f.ty, &f.span, here);
                self.borrow_local(local, &f.span)
            }
            Kind::Copy(p) | Kind::Move(p) => return self.called(p),
            _ => self.borrow(f, false, None, &f.span),
        };

        self.nodes[self.at].is_call = true;
        to
    }
    fn borrow_local(&mut self, local: usize, span: &Span) -> usize {
        let to = self.held(vec![], span);
        self.then(Act::Borrow { to, place: Place::of(local), mutable: false, carries: true }, span);
        to
    }

    /// The arguments that a result can hold borrows of.
    fn not_functions<'e>(&self, xs: &'e [Expr], values: &[Option<usize>]) -> Vec<(&'e Expr, usize)> {
        let all = xs.iter().zip(values).filter(|(x, _)| !matches!(x.ty.strip(), Ty::Fn(..)));
        all.filter_map(|(x, v)| Some((x, (*v)?))).collect()
    }

    fn call(&mut self, name: &str, xs: &[Expr], e: &Expr) -> Option<usize> {
        // The borrows in a guard would have to last exactly as long as these.
        if matches!(&e.ty, Ty::Named(n, of) if n == "Mutex" && self.holds(&of[0])) {
            self.errors.push(CheckError {
                help: Some("give it a value of its own, such as a copy made with `.clone`".into()),
                ..CheckError::new("move-out-of-borrow", &e.span, "a `Mutex` can't hold borrowed values")
            });
        }

        let f = self.program.fns.get(name);
        self.scope(false, |b| {
            let first = b.nodes.len();
            let values = b.arguments(name, xs);
            b.use_all(&values, &e.span);
            b.give_functions(name, xs, &values, &e.span);

            for &i in f.iter().flat_map(|f| &f.lending.together) {
                if let (Ty::RefMut(_), Some(value)) = (&xs[i].ty, values[i]) {
                    b.then(Act::Together(value), &xs[i].span);
                }
            }

            let given = b.not_functions(xs, &values);
            let is_generic = f.is_some_and(|f| !f.generics.is_empty());

            if !is_generic {
                let changed = xs.iter().filter_map(|x| if let Ty::RefMut(t) = &x.ty { Some(&**t) } else { None });
                b.changed.extend(changed.cloned());
            }

            let lent = |&(i, inside): &(usize, bool)| lent(f?, &values, i, inside);

            if let Some(f) = f.filter(|_| is_generic) {
                // `extend &mut more` keeps what is inside.
                let is_lent = |i: usize| matches!(f.params[i].1, Ty::RefMut(_) | Ty::Ref(_));
                b.store(xs, &values, is_lent, &e.span);
            }

            if (0..xs.len()).any(|i| matches!(xs[i].ty.strip(), Ty::Fn(..)) && b.is_kept(name, i)) {
                // What keeps a function can call it later.
                for node in &mut b.nodes[first..] {
                    let Act::Borrow { place, .. } = &node.act else { continue };
                    node.is_for_later |= matches!(b.locals[place.local].ty.strip(), Ty::Fn(..));
                }
            }

            for k in f.iter().flat_map(|f| &f.lending.kept) {
                if let (Some(into), Some(from)) = (values[k.into], lent(&(k.from, k.inside))) {
                    let is_borrowed = matches!(xs[k.into].ty, Ty::RefMut(_));
                    let (mutable, behind) = (is_borrowed || k.behind, is_borrowed && k.behind);
                    b.then(Act::Store { into, mutable, behind, from: vec![from] }, &e.span);
                }
            }

            if !b.holds(&e.ty) {
                return None;
            }

            let from: Vec<From> = match f.map(|f| &f.lending.returned) {
                _ if matches!(e.ty, Ty::Future(_)) && f.is_some_and(|f| f.is_async) => {
                    values.iter().flatten().map(|v| From::Same(*v)).collect()
                }
                // A function that calls itself is asked before it is known.
                Some(returned) if !returned.is_empty() || f.is_some_and(|f| f.lending.given.is_some()) => {
                    returned.iter().filter_map(lent).collect()
                }
                _ if is_generic => given.iter().map(|(x, v)| inside(x, *v)).collect(),
                _ => given.iter().map(|(_, v)| From::Same(*v)).collect(),
            };

            for node in &mut b.nodes[first..] {
                node.is_for_later |= matches!(node.act, Act::Borrow { to, .. } if from.contains(&From::Same(to)));
            }

            b.mark_parts(first, name, xs, e);

            Some(if is_generic { b.held(from, &e.span) } else { b.made(from, &e.ty, &e.span) })
        })
    }

    fn std(&mut self, name: &str, xs: &[Expr], e: &Expr) -> Option<usize> {
        if let ("print" | "eprint" | "log", Kind::Ref(x)) = (name, &xs.first().map_or(&Kind::Unit, |x| &x.kind)) {
            if let Kind::Format(parts) = &x.kind {
                self.holes(parts, &e.span);
                return None;
            }
        }

        let is_statement = matches!(name, "print" | "eprint" | "log" | "assert");
        let is_step = name.starts_with("steps.") || matches!(name, "items.copied" | "items.borrowed" | "items.owned");
        self.scope_as(Scope { locals: Vec::new(), is_statement, is_std: !is_step }, |b| {
            let first = b.nodes.len();
            let values = b.arguments(name, xs);
            let is_of_part = |x: &Expr| matches!(&x.kind, Kind::Ref(p) if is_part(p));

            if name == "clone" && !is_of_part(&xs[0]) {
                let borrow = b.nodes[first..].iter_mut().rfind(|n| matches!(n.act, Act::Borrow { .. }));
                borrow.into_iter().for_each(|n| n.clone_until = Some(e.span.end));
            }

            b.use_all(&values, &e.span);
            b.give_functions(name, xs, &values, &e.span);
            let lent = b.given_back(name, xs, &values);
            let given = b.not_functions(xs, &values);

            if matches!(name, "vector.insert" | "vector.append" | "replace") {
                b.store(xs, &values, |_| name == "vector.append", &e.span);
            }

            if name.starts_with("tasks.") {
                b.store(xs, &values, |_| false, &e.span);
            }

            if let ("steps.next", [walk, Expr { kind: Kind::Closure { body, .. }, .. }]) = (name, xs) {
                b.check_items(&walk.ty, body, &e.span);
            }

            if is_step || name == "items.collect" {
                b.mark_items(first, xs, e);
            }

            // The steps of a chain keep all they use until the last one.
            if is_step {
                let from = values.iter().flatten().map(|v| From::Same(*v)).chain(lent.clone()).collect();
                let steps = b.held(from, &e.span);
                let of = if name.starts_with("steps.zip") { &given[..] } else { &given[..given.len().min(1)] };
                let items = of.iter().map(|(x, v)| b.items_of(x, *v)).chain(lent).collect();
                let items = b.held(items, &e.span);
                b.items.insert(steps, items);
                return Some(steps);
            }

            // The characters are copied if a borrow of the text is in the way.
            if !b.holds(&e.ty) && !is_part(e) {
                return None;
            }

            b.mark_parts(first, name, xs, e);

            if name.starts_with("string.each_") {
                // The loop needs the text and what it looks for, and a part only the text.
                let all = b.held(given.iter().map(|(_, v)| From::Same(*v)).collect(), &e.span);
                let parts = b.held(vec![From::Same(given[0].1)], &e.span);
                b.items.insert(all, parts);
                return Some(all);
            }

            let lends = is_part(e) || matches!(name, "map.keys" | "map.values" | "option.lent" | "string.part_of");
            // `unwrap_or` can give back its default as it is.
            let is_same = |x: &Expr| lends || x.ty == e.ty;
            let from = given.iter().map(|(x, v)| match b.items.get(v) {
                Some(items) => From::Same(*items),
                None if is_same(x) => From::Same(*v),
                None => inside(x, *v),
            });
            let from = from.chain(lent).collect();
            let is_made = xs.iter().any(|x| matches!(x.ty.strip(), Ty::Fn(..)));
            Some(if is_made { b.made(from, &e.ty, &e.span) } else { b.held(from, &e.span) })
        })
    }

    /// Remembers how to copy what a chain lends.
    fn mark_items(&mut self, first: usize, xs: &[Expr], e: &Expr) {
        let of = &xs[0].span;
        let is_step = e.span.start == of.start && e.span.end > of.end || e.span == *of;
        let copy = copier(&e.ty).and_then(|copy| Fix::after(&e.span, &copy)).filter(|_| is_step);

        for node in &mut self.nodes[first..] {
            if matches!(node.act, Act::Borrow { .. }) && of.start <= node.span.start && node.span.end <= of.end {
                node.copy = copy.clone();
            }
        }
    }

    /// Remembers what the borrows of a text in the first argument are for. The last call of
    /// `text.trim.words` says it best.
    fn mark_parts(&mut self, first: usize, name: &str, xs: &[Expr], e: &Expr) {
        let Some(of) = xs.first() else { return };
        let is_new = gives_parts(name);

        let kind = match &e.ty {
            _ if name == "string_bytes" => PartKind::Bytes,
            _ if name.starts_with("string.each_") => PartKind::Loop,
            Ty::Ref(t) if **t == Ty::Str => PartKind::One,
            Ty::Vector(t) if **t == Ty::Str.by_ref() => PartKind::List,
            Ty::Option(t) if **t == Ty::Str.by_ref() => PartKind::Option,
            t if has_text_borrow(t) => PartKind::Other,
            _ => return,
        };
        let copy = match kind {
            PartKind::One => Fix::after(&e.span, if has_no_arguments(e) { ".clone" } else { " |> .clone" }),
            _ => copier(&e.ty).and_then(|copy| Fix::after(&e.span, &copy)),
        };

        for node in &mut self.nodes[first..] {
            let is_there = of.span.start <= node.span.start && node.span.end <= of.span.end;

            if is_there && matches!(node.act, Act::Borrow { .. }) && (is_new || node.part.is_some()) {
                // In `text.words |> .tally` the words can be copied, but not a Map with them.
                let copy = copy.clone().or(node.part.take().and_then(|p| p.copy));
                node.part = Some(TextPart { kind, span: e.span.clone(), copy, is_field: false });
            }
        }
    }

    /// What the library gets from the functions in `xs`.
    fn given_back(&mut self, name: &str, xs: &[Expr], values: &[Option<usize>]) -> Vec<From> {
        let mut all = Vec::new();

        for (x, value) in xs.iter().zip(values) {
            let (Ty::Fn(_, ret), Some(mut value)) = (x.ty.strip(), *value) else { continue };

            if !self.holds(ret) {
                continue;
            }

            let mut is_changing = matches!(x.ty, Ty::RefMut(_));

            if matches!(x.kind, Kind::Closure { .. }) {
                // The library takes it, and drops it when it is done.
                is_changing |= self.bodies.last().is_some_and(|b| b.captures.iter().any(|c| c.how == How::Change));
                let here = self.scopes.iter().rposition(|s| s.is_std || s.is_statement);
                let local = self.temporary(Some(value), &x.ty, &x.span, here);
                value = self.borrow_local(local, &x.span);
            }

            if is_changing && !is_called_once(name) {
                self.then(Act::Together(value), &x.span);
            }

            all.push(From::Result(value));
        }

        all
    }

    /// A step can keep an item while it asks for the next one.
    fn check_items(&mut self, of: &Ty, next: &Expr, span: &Span) {
        let Kind::Call(next, _) = &next.kind else { return };

        if self.program.fns.get(next).is_some_and(|f| f.lending.returned.contains(&(0, false))) {
            let message = format!("the items of a `{of}` are borrowed from it only until the next one");
            self.errors.push(CheckError {
                help: Some("use a loop, which is done with an item before it asks for the next".into()),
                ..CheckError::new("borrow-outlives-value", span, message)
            });
        }
    }

    /// The first argument can keep the others: `names.push name`.
    fn store(&mut self, xs: &[Expr], values: &[Option<usize>], is_lent: impl Fn(usize) -> bool, span: &Span) {
        let (Some(Expr { ty: Ty::RefMut(t), .. }), Some(Some(into))) = (xs.first(), values.first()) else { return };

        if !self.holds(t) {
            return;
        }

        let kept =
            |(i, v): (usize, &Option<usize>)| v.map(|v| if is_lent(i) { From::Inside(v) } else { From::Same(v) });
        let from: Vec<From> = values.iter().enumerate().skip(1).filter_map(kept).collect();

        if !from.is_empty() {
            self.then(Act::Store { into: *into, mutable: true, behind: false, from }, span);
        }
    }

    // ------------------------------------------------------------- closures

    /// A closure borrows, or takes, what its body uses from outside. The body
    /// of a `Task.scope` runs only `once`.
    fn closure(&mut self, params: &[(String, Ty)], body: &Expr, moves: bool, once: bool, span: &Span) -> usize {
        let is_brief = self.given.as_ref().is_some_and(|g| g.is_brief);
        let given = self.given.take().map(|g| g.with);
        let is_for_std = std::mem::take(&mut self.is_for_std);
        let is_for_one_call = std::mem::take(&mut self.is_for_one_call);
        let first = self.locals.len();
        let at = self.at;
        let nodes = std::mem::take(&mut self.nodes);
        let scopes = std::mem::take(&mut self.scopes);
        let loops = std::mem::take(&mut self.loops);
        let inline = self.inline.take();
        let lasting = std::mem::take(&mut self.lasting);
        let is_async = std::mem::replace(&mut self.is_async, once);
        let origins = self.body(params, body);
        self.is_async = is_async;
        let inner = std::mem::replace(&mut self.nodes, nodes);
        self.scopes = scopes;
        self.loops = loops;
        self.inline = inline;
        self.lasting = lasting;
        self.at = at;

        let to = self.held(vec![], span);
        let mut captures = captures(&inner, first, moves);

        for c in &mut captures {
            if self.spawns(&self.locals[c.place.local].ty) {
                // What it spawns could borrow from the function itself.
                let message = "a `fun` or an inner scope can't use the tasks of the scope around it";
                self.errors.push(CheckError {
                    help: Some("spawn them in a loop, or in the scope itself".into()),
                    ..CheckError::new("unsupported", &c.span, message)
                });
            }

            let ty = self.type_of(&c.place);
            let is_function = c.place.path.is_empty() && self.locals[c.place.local].moves;

            if moves && (is_function || ty.as_ref().is_some_and(|t| self.is_moved(t))) {
                c.how = How::Take;
            }

            c.is_own = moves || c.how == How::Take;
            c.is_short = match once {
                true => c.is_own && !matches!(ty, Some(Ty::RefMut(_))),
                false => c.is_own || c.how == How::Change,
            };
        }

        for c in captures.iter().filter(|c| !c.is_own) {
            let (place, mutable, carries) = (c.place.clone(), c.how == How::Change, self.locals[c.place.local].holds);
            self.then(Act::Borrow { to, place, mutable, carries }, &c.span);
            self.nodes[self.at].is_capture = true;
        }

        let gives = !once && self.holds(&body.ty);
        let result = gives.then(|| self.held(vec![], span));

        if let Some(result) = result {
            let env = self.unnamed();
            self.locals[env].is_env = true;

            // One call uses what the closure changes only once.
            for c in captures.iter_mut().filter(|c| !c.is_own) {
                c.is_short &= !is_for_one_call && !self.is_given_function(c.place.local);
            }

            let changes = captures.iter().find(|c| c.how == How::Change).map(|c| (c.place.clone(), c.span.clone()));
            let gives_future = matches!(&body.ty, Ty::Future(t) if !self.holds(t));
            self.locals[result].closure = Some(Closure { span: span.clone(), env, gives_future, changes });
            self.locals[result].result_of = Some(first);
            self.locals[result].is_brief = is_brief && !is_for_std && params.iter().any(|(_, t)| self.holds(t));
            self.then(Act::Borrow { to, place: Place::of(result), mutable: false, carries: true }, span);
        }

        let how = captures.iter().map(|c| c.how).fold(How::Look, |a, b| if b > a { b } else { a });
        let how = if moves && how == How::Take { How::Look } else { how };
        let is_exact = params.iter().any(|(_, t)| is_exact(self.program, t));
        let of = |number, name: &str| {
            let origins = origins.iter().filter(|o| o.1 == number).map(|o| (o.0, o.2)).collect();
            Given { number, name: name.into(), first, result, is_exact, how, origins }
        };
        let params = self.given_params(params, given, to, of, span);
        self.store_captured(&inner, first, &captures, &params, result, span);

        for c in captures.iter().filter(|c| c.is_own) {
            let place = c.place.clone();

            if self.locals[place.local].holds {
                self.then(Act::Load { to, place: place.clone() }, &c.span);
            }

            if c.how != How::Take {
                self.then(Act::Read(place), &c.span);
            } else if self.lasting.contains(&place.local) {
                // The caller still has what the parameter leads to.
                let from = self.load(place.clone(), &c.span);
                self.then(Act::Move(place.clone()), &c.span);
                self.then(Act::StoreAt { into: place, from }, &c.span);
            } else {
                self.then(Act::Move(place), &c.span);
            }
        }

        // It can have parentheses: `(.split_once "=")`.
        let is_short = body.span.start <= span.start + 1;
        self.bodies.push(Body { nodes: inner, captures, is_closure: true, is_short });
        to
    }

    /// Is it a parameter with a function that changes something? What that gives is only
    /// known where the function around it is called.
    fn is_given_function(&self, local: usize) -> bool {
        let function = &self.locals[local].function;
        function.changes.is_none() && !function.calls.is_empty()
    }

    /// For each parameter of a closure that can hold borrows, what holds those
    /// that it is called with.
    fn given_params(
        &mut self,
        params: &[(String, Ty)],
        given: Option<Vec<Vec<From>>>,
        closure: usize,
        of: impl Fn(usize, &str) -> Given,
        span: &Span,
    ) -> HashMap<usize, usize> {
        let mut all = HashMap::new();

        for (i, (name, ty)) in params.iter().enumerate() {
            if !self.holds(ty) {
                continue;
            }

            let holder = match &given {
                Some(given) => self.held(given.get(i).or(given.last()).cloned().unwrap_or_default(), span),
                None => {
                    // Whoever has a borrow of this has what comes in later.
                    let holder = self.held(vec![], span);
                    self.locals[holder].given = Some(of(i, name));

                    for to in [holder, closure] {
                        let place = Place::of(holder);
                        self.then(Act::Borrow { to, place, mutable: false, carries: true }, span);
                    }

                    holder
                }
            };

            all.insert(self.names[name], holder);
        }

        all
    }

    /// What the body stores in variables from outside, they can hold as soon as
    /// the closure is made: nobody knows when it runs, or how often. So its
    /// steps come here too, without those that only the closure's own checks
    /// need. `params` says what holds the borrows that each parameter gets, and
    /// `result` those that the closure gives.
    fn store_captured(
        &mut self,
        inner: &[Node],
        first: usize,
        captures: &[Capture],
        params: &HashMap<usize, usize>,
        result: Option<usize>,
        span: &Span,
    ) {
        let stores = |act: &Act| match act {
            Act::Store { .. } | Act::StoreAt { .. } | Act::Give { .. } => true,
            Act::Return(_) => result.is_some(),
            _ => false,
        };

        if !inner.iter().any(|n| stores(&n.act)) {
            return;
        }

        self.then(Act::Nothing, span);
        let start = self.at;
        let end = self.add(Act::Nothing, span);
        let offset = self.nodes.len();
        let env = result.and_then(|r| self.locals[r].closure.as_ref()).map(|c| c.env);
        let mut lent = Vec::new();

        for (i, node) in inner.iter().enumerate() {
            let mut next: Vec<usize> = node.next.iter().map(|n| n + offset).collect();

            if stores(&node.act) {
                next.push(end);
            }

            let act = match &node.act {
                Act::Borrow { to, place, mutable, .. } if place.local < first => {
                    if let (Some(env), Some(c)) = (env, short_capture(place, captures)) {
                        let (place, mutable) = (Place::of(env), !c.is_own);
                        lent.push((offset + i, Act::Borrow { to: *to, place, mutable, carries: false }));
                    }

                    captured_borrow(*to, place, *mutable, captures).unwrap_or(node.act.clone())
                }
                Act::Hold { to, from } if from.is_empty() && params.contains_key(to) => {
                    Act::Hold { to: *to, from: vec![From::Same(params[to])] }
                }
                Act::Write(p) if p.local < first => Act::Nothing,
                Act::Return(from) if result.is_some() => Act::StoreAt { into: Place::of(result.unwrap()), from: *from },
                Act::Read(_) | Act::Move(_) | Act::Change(_) | Act::Use(_) | Act::Wait(_) | Act::Return(_) => {
                    Act::Nothing
                }
                act => act.clone(),
            };

            let (span, is_call) = (node.span.clone(), node.is_call);
            let (is_for_later, part, copy) = (node.is_for_later, node.part.clone(), node.copy.clone());
            self.nodes.push(Node {
                clone_until: None,
                is_inside: true,
                is_call,
                is_capture: false,
                is_for_later,
                lent: None,
                part,
                copy,
                act,
                span,
                next,
            });
        }

        for (at, act) in lent {
            let more = self.add(act, &self.nodes[at].span.clone());
            self.nodes[more].is_inside = true;
            self.nodes[more].next = std::mem::replace(&mut self.nodes[at].next, vec![more]);
        }

        self.nodes[start].next.extend([offset, end]);
        self.nodes[end].next.push(start);
        self.at = end;
    }

    // ------------------------------------------------------------- branches

    /// What holds the result of a branch, whichever is taken.
    fn result(&mut self, ty: &Ty) -> Option<usize> {
        self.holds(ty).then(|| self.unnamed())
    }
    fn hold_result(&mut self, result: Option<usize>, value: Option<usize>, span: &Span) {
        if let (Some(to), Some(value)) = (result, value) {
            self.then(Act::Hold { to, from: vec![From::Same(value)] }, span);
        }
    }
    fn join(&mut self, ends: &[usize]) {
        let node = self.add(Act::Nothing, &(0..0));

        for &end in ends {
            self.nodes[end].next.push(node);
        }

        self.at = node;
    }

    /// The value of a `match` or a `let` with a pattern, in a place of its own.
    fn subject(&mut self, e: &Expr) -> Place {
        self.lasts = self.scope_of_names();
        let value = self.scope(true, |b| b.value(e));
        self.lasts = None;
        Place::of(self.temporary(value, &e.ty, &e.span, self.scope_of_names()))
    }

    /// A name for all of the subject has it now. After any other pattern, what is left of it
    /// still has its `drop`.
    fn leave_subject(&mut self, on: Place, pat: &Pat, span: &Span) {
        if matches!(pat, Pat::Bind(_, _, false)) && self.locals[on.local].has_drop {
            self.then(Act::Move(on), span);
        }
    }

    fn arms(&mut self, subject: &Expr, arms: &[Arm], e: &Expr, lasts: Option<usize>) -> Option<usize> {
        let on = self.subject(subject);
        let result = self.result(&e.ty);
        let mut ends = Vec::new();

        for arm in arms {
            self.then(Act::Use(on.local), &subject.span);
            let test = self.at;
            let mut otherwise = vec![test];
            self.scope(false, |b| {
                if let Some((pat, guard)) = &arm.guard {
                    b.scope(false, |b| {
                        b.bind_borrowed(pat, on.clone(), &subject.ty, &guard.span);
                        b.tail(guard);
                    });
                    otherwise.push(b.at);
                }

                b.bind(&arm.pat, on.clone(), &subject.ty, &arm.body.span);
                b.leave_subject(on.clone(), &arm.pat, &subject.span);
                b.lasts = lasts;
                let value = b.tail(&arm.body);
                b.lasts = None;
                b.hold_result(result, value, &arm.body.span);
            });
            ends.push(self.at);
            self.join(&otherwise);
        }

        self.join(&ends);
        result
    }

    // ------------------------------------------------------------- patterns

    fn bind(&mut self, pat: &Pat, value: Place, ty: &Ty, span: &Span) {
        if matches!(pat, Pat::Bind(_, _, false)) {
            return self.bind_part(pat, value, None, span);
        }

        let (value, seen) = through(value, ty, None);
        self.bind_part(pat, value, seen, span);
    }
    fn bind_borrowed(&mut self, pat: &Pat, value: Place, ty: &Ty, span: &Span) {
        let (value, seen) = through(value, ty, Some(false));
        self.bind_part(pat, value, seen.map(|_| false), span);
    }

    /// `seen` says if the part is behind a reference, and if that is a `&mut`.
    fn bind_part(&mut self, pat: &Pat, place: Place, seen: Option<bool>, span: &Span) {
        match pat {
            Pat::Wild | Pat::Bool(_) | Pat::Int(_) | Pat::Char(_) | Pat::Range(..) | Pat::Str(_) => {}
            Pat::Rust(_, p) => {
                let part = self.held(vec![], span);
                self.bind_part(p, Place::of(part), None, span);
            }
            Pat::Bind(name, ty, copy) => {
                let held = match seen {
                    Some(mutable) if !copy => {
                        let to = self.held(vec![], span);
                        let carries = matches!(ty, Ty::Ref(t) | Ty::RefMut(t) if self.holds(t));
                        self.then(Act::Borrow { to, place, mutable, carries }, span);
                        Some(to)
                    }
                    _ => self.holds(ty).then(|| self.load(place, span)),
                };

                let local = self.declare(name, ty, span);
                self.hold_result(Some(local), held, span);
            }
            Pat::Deref(mutable, p) => self.bind_part(p, place.then(Step::Deref(*mutable)), Some(*mutable), span),
            Pat::As(p, b) => {
                self.bind_part(p, place.clone(), seen, span);
                self.bind_part(b, place, seen, span);
            }
            Pat::Tuple(_, ps) => {
                for (i, p) in ps.iter().enumerate() {
                    self.bind_part(p, place.clone().then(Step::Field(i.to_string())), seen, span);
                }
            }
            Pat::Struct(_, fields) => {
                for (field, p) in fields {
                    self.bind_part(p, place.clone().then(Step::Field(field.name.clone())), seen, span);
                }
            }
            Pat::Variant(_, variant, ps) => {
                for (i, p) in ps.iter().enumerate() {
                    let step = Step::Field(format!("{}.{i}", variant.name));
                    self.bind_part(p, place.clone().then(step), seen, span);
                }
            }
            Pat::Slice { before, rest, after, .. } => {
                for p in before.iter().chain(rest.as_deref()).chain(after) {
                    self.bind_part(p, place.clone().then(Step::Item), seen, span);
                }
            }
        }
    }

    // ------------------------------------------------------------- statements

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { pat, value, else_ } => {
                self.keeps_mut_borrow |= is_mut_borrow(&value.ty);
                let on = self.subject(value);

                if let Some(e) = else_ {
                    self.then(Act::Use(on.local), &value.span);
                    let test = self.at;
                    self.tail(e);
                    self.stop();
                    self.at = test;
                }

                self.bind(pat, on.clone(), &value.ty, &value.span);

                if self.locals[on.local].name.is_none() && self.has_lock(&value.ty, &mut Vec::new()) {
                    // The names of the pattern have it now.
                    self.then(Act::Move(on), &value.span);
                } else {
                    self.leave_subject(on, pat, &value.span);
                }
            }
            Stmt::Assign(place, value) => {
                self.lasts = self.scope_of_names();
                let new = self.scope(true, |b| b.value(value));
                self.lasts = None;
                self.scope(true, |b| {
                    let into = b.place(place);
                    b.then(Act::Write(into.clone()), &place.span);

                    if let Some(from) = new {
                        b.then(Act::StoreAt { into, from }, &place.span);
                    }
                });
            }
            Stmt::Update(place, _, value, ..) => {
                self.scope(true, |b| b.value(value));
                self.scope(true, |b| {
                    let into = b.place(place);
                    b.then(Act::Change(into), &place.span);
                });
            }
            Stmt::For { par, pat, iter, body } => self.scope(true, |b| b.for_loop(*par, pat, iter, body)),
            Stmt::While(test, body) => {
                self.then(Act::Nothing, &test.span);
                let head = self.at;
                self.tail(test);
                self.repeat(head, !matches!(test.kind, Kind::Bool(true)), |b| {
                    b.tail(body);
                });
            }
            Stmt::Expr(e) => {
                self.scope(true, |b| b.value(e));
            }
        }
    }

    /// Go round from `head`, or on after the loop if it `ends` without a
    /// `break`.
    fn repeat(&mut self, head: usize, ends: bool, body: impl FnOnce(&mut Self)) {
        let exit = self.add(Act::Nothing, &(0..0));

        if ends {
            self.go_to(exit);
        }

        self.loops.push(Loop { head, exit, scopes: self.scopes.len() });
        self.scope(false, |b| {
            // Tasks go on while the loop runs, even if it never ends.
            let all = b.scopes.iter().flat_map(|s| &s.locals).copied();
            let tasks: Vec<usize> = all.filter(|l| b.spawns(&b.locals[*l].ty)).collect();
            tasks.into_iter().for_each(|l| b.then(Act::Use(l), &(0..0)));
            body(b)
        });
        self.go_to(head);
        self.loops.pop();
        self.at = exit;
    }

    fn for_loop(&mut self, par: bool, pat: &Pat, iter: &Iter, body: &Expr) {
        let (items, item) = match iter {
            Iter::Range(a, b, _) => {
                self.value(a);
                self.value(b);
                (None, a.ty.clone())
            }
            Iter::Items(x) => {
                let wrap = |t: &Ty| match &x.ty {
                    Ty::Ref(_) => t.clone().by_ref(),
                    Ty::RefMut(_) => Ty::RefMut(Box::new(t.clone())),
                    _ => t.clone(),
                };

                let item = match x.ty.strip() {
                    Ty::Vector(t) => wrap(t),
                    Ty::Map(k, v) => {
                        let key = if matches!(x.ty, Ty::Map(..)) { (**k).clone() } else { (**k).clone().by_ref() };
                        Ty::Tuple(vec![key, wrap(v)])
                    }
                    Ty::Range(t) => (**t).clone(),
                    _ => Ty::Unit,
                };

                (self.value(x), item)
            }
            Iter::User(x, next) => {
                let value = self.value(x);

                let item = match self.program.fns.get(next).map(|f| &f.ret) {
                    Some(Ty::Option(item)) => (**item).clone(),
                    _ => Ty::Unit,
                };

                (value, item)
            }
            Iter::Rust(x, _) => {
                self.value(x);
                (None, Ty::Unit)
            }
        };

        let span = &body.span;
        self.then(Act::Nothing, span);
        let head = self.at;
        self.use_all(&[items], span);

        if let (true, Iter::Items(x)) = (par, iter) {
            self.goes_to_threads(None, &item, Need::Send, true, &x.span);
        }

        self.repeat(head, true, |b| {
            let (first, start) = (b.locals.len(), b.nodes.len());
            let from = items.map(|all| From::Same(*b.items.get(&all).unwrap_or(&all)));
            let value = b.held(from.into_iter().collect(), span);
            b.bind(pat, Place::of(value), &item, span);
            b.scope(true, |b| b.value(body));

            if par {
                for c in captures(&b.nodes[start..], first, false) {
                    let name = b.locals[c.place.local].name.clone();
                    b.goes_to_threads(name.as_deref(), &b.type_within(&c.place), Need::Sync, true, &c.span);
                }
            }
        });
    }

    /// The argument `i` of a Rust function, which another thread may get.
    fn value_for_rust(&mut self, f: &RustFn, i: usize, x: &Expr) -> Option<usize> {
        let value = self.value(x);

        for need in f.to_threads.iter().filter(|t| t.0 == i).map(|t| if t.1 { Need::Sync } else { Need::Send }) {
            if !matches!(x.kind, Kind::Closure { .. }) {
                self.goes_to_threads(None, &x.ty, need, false, &x.span);
                continue;
            }

            let captures = self.bodies.last().map(|b| b.captures.as_slice()).unwrap_or_default();
            let captures: Vec<_> =
                captures.iter().map(|c| (c.place.clone(), c.how, c.is_own, c.span.clone())).collect();

            for (place, how, is_own, span) in captures {
                // A closure with a `&` to it shares it.
                let need = if is_own || how == How::Change { need } else { Need::Sync };
                let name = self.locals[place.local].name.clone();
                self.goes_to_threads(name.as_deref(), &self.type_within(&place), need, false, &span);
            }
        }

        value
    }

    /// Another thread gets the variable `name`, or a value if there is no name: in the body of
    /// a `par for`, or through a Rust function.
    fn goes_to_threads(&mut self, name: Option<&str>, ty: &Ty, need: Need, is_par: bool, span: &Span) {
        let Some(stays) = threads::stays(self.program, ty, need) else { return };
        let is_rc = matches!(&stays, Ty::Named(n, _) if n == "Rust.std.rc.Rc");

        let (why, help) = if threads::stays(self.program, &stays, Need::Send).is_some() {
            let help = match is_rc {
                true => "use `Rust.std.sync.Arc`",
                false if is_par => "use an ordinary `for`, or tasks",
                false => "make it on the thread that uses it",
            };
            (format!("a `{stays}` stays on the thread that made it"), help)
        } else {
            let help = match name {
                None if is_par => "write `move` before the list, so that each item goes to one thread",
                _ => "put it in a `Mutex`",
            };
            (format!("only one thread at a time can use a `{stays}`"), help)
        };

        let what = name.map_or("this".into(), |name| format!("`{name}`"));
        let used = if is_par { "used in a `par for`" } else { "given to another thread" };
        self.errors.push(CheckError {
            help: Some(help.into()),
            ..CheckError::new("data-race", span, format!("{what} can't be {used}: {why}"))
        });
    }
}

/// The borrows that `Lending` means with `i` and `inside`, in a call of `f`.
fn lent(f: &Function, values: &[Option<usize>], i: usize, inside: bool) -> Option<From> {
    let value = (*values.get(i)?)?;
    Some(match &f.params[i].1 {
        t if matches!(t.strip(), Ty::Fn(..)) && inside => From::Result(value),
        Ty::Ref(_) | Ty::RefMut(_) if inside => From::Inside(value),
        _ => From::Same(value),
    })
}
fn inside(x: &Expr, value: usize) -> From {
    if matches!(x.ty, Ty::Ref(_) | Ty::RefMut(_)) {
        From::Inside(value)
    } else {
        From::Same(value)
    }
}
/// The value a reference leads to.
fn through(mut place: Place, ty: &Ty, seen: Option<bool>) -> (Place, Option<bool>) {
    match ty {
        Ty::Ref(_) | Ty::RefMut(_) => {
            let mutable = matches!(ty, Ty::RefMut(_));
            place = place.then(Step::Deref(mutable));
            (place, Some(mutable))
        }
        _ => (place, seen),
    }
}

/// The expression that a block's value comes from.
fn last(e: &Expr) -> &Expr {
    match &e.kind {
        Kind::Block(_, Some(tail)) => last(tail),
        _ => e,
    }
}

#[derive(Clone, Copy, PartialEq, PartialOrd)]
pub enum How {
    Look,
    Change,
    Take,
}

/// What a closure owns or changes, if this place is in it. A borrow of that, made in the
/// body, can't last longer than until the next call.
pub fn short_capture<'c>(place: &Place, captures: &'c [Capture]) -> Option<&'c Capture> {
    let is_outside = place.path.contains(&Step::Deref(false));
    captures.iter().find(|c| !is_outside && c.is_short && place.is_in(&c.place))
}

/// The borrow that is made when the closure is, for one that its body makes of
/// this place. Nothing, if that is the same one.
fn captured_borrow(to: usize, place: &Place, mutable: bool, captures: &[Capture]) -> Option<Act> {
    let c = captures.iter().find(|c| place.is_in(&c.place))?;

    if c.is_own {
        // The closure's own value can't be lent for longer, but what it leads to can.
        // A write can keep a parameter inside the closure itself.
        return (!mutable).then(|| Act::Load { to, place: c.place.clone() });
    }

    let rest = &place.path[c.place.path.len()..];
    let is_same = rest.iter().any(|s| matches!(s, Step::Deref(_)));
    let (place, mutable) = (c.place.clone(), c.how == How::Change);
    (!is_same).then_some(Act::Borrow { to, place, mutable, carries: true })
}

/// What a closure's body uses of the variables before `first`.
fn captures(body: &[Node], first: usize, moves: bool) -> Vec<Capture> {
    let mut all: Vec<Capture> = Vec::new();

    for node in body.iter().filter(|n| !n.is_inside) {
        let (how, place) = match &node.act {
            Act::Read(p) | Act::Load { place: p, .. } | Act::Borrow { place: p, mutable: false, .. } => (How::Look, p),
            Act::Borrow { place: p, .. } | Act::Write(p) | Act::Change(p) => (How::Change, p),
            Act::Move(p) => (How::Take, p),
            _ => continue,
        };

        if place.local >= first {
            continue;
        }

        let mut place = place.clone();
        let is_end = |s: &Step| *s == Step::Item || (moves || how == How::Take) && matches!(s, Step::Deref(_));

        if let Some(end) = place.path.iter().position(is_end) {
            place.path.truncate(end);
        }

        let mut how = how;
        // One borrow of `order` instead of one of it and one of `order.items`.
        all.retain(|other| {
            let p = &other.place;
            let overlaps = p.local == place.local && p.path.iter().zip(&place.path).all(|(a, b)| a == b);

            if overlaps {
                place.path.truncate(p.path.len());
                how = if other.how > how { other.how } else { how };
            }

            !overlaps
        });
        all.push(Capture { how, place, span: node.span.clone(), is_own: false, is_short: false });
    }

    all
}

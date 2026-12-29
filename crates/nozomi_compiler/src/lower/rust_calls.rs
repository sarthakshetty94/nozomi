//! Calls of Rust functions, and values of Rust types.
//!
//! An argument has the Nozomi type that fits the Rust parameter best: a
//! borrowed String for a `&str`, a Vector for a `Vec<T>`. `rust/convert.rs`
//! prints the conversions.

use super::calls::is_made_here;
use super::*;
use crate::rust_crates::{
    has_unnamed, is_version_of, near, Path, RustFn, Text, TextAs, INDEX, INDEX_MUT, ITEM, LENT_ITEM,
};

pub(super) fn is_rust(t: &Ty) -> bool {
    matches!(t, Ty::Named(n, _) if n.starts_with("Rust."))
}
/// Is there a Rust type with others in its brackets in this one?
pub(super) fn has_brackets(t: &Ty) -> bool {
    match t {
        Ty::Vector(t) | Ty::Option(t) | Ty::Ref(t) | Ty::RefMut(t) => has_brackets(t),
        Ty::Map(a, b) | Ty::Result(a, b) => has_brackets(a) || has_brackets(b),
        Ty::Tuple(ts) => ts.iter().any(has_brackets),
        Ty::Named(_, ts) => is_rust(t) && !ts.is_empty() || ts.iter().any(has_brackets),
        _ => false,
    }
}

/// Can a value be lent as the other type, whatever is already lent in it?
fn lends_as(from: &Ty, want: &Ty) -> bool {
    match (from, want) {
        (Ty::Ref(from), want) => lends_as(from, want),
        (Ty::Vector(a), Ty::Vector(b)) | (Ty::Option(a), Ty::Option(b)) => lends_as(a, b),
        (Ty::Result(a, x), Ty::Result(b, y)) => lends_as(a, b) && lends_as(x, y),
        (Ty::Tuple(a), Ty::Tuple(b)) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| lends_as(a, b)),
        (from, want) => from == want,
    }
}

fn made(path: Path, params: Vec<RustTy>, xs: Vec<Expr>, ret: RustTy, ty: Ty, span: &Span) -> Expr {
    let lends = (0..xs.len()).map(|i| (i, false)).collect();
    let f = RustFn {
        path,
        params,
        ret,
        generics: vec![],
        is_unsafe: false,
        is_value: false,
        lends,
        keeps: vec![],
        to_threads: vec![],
    };
    ex(Kind::Rust(bx(f), xs), ty, span)
}
/// A list that is written out has a length: `[1, 2]` for a `[u32; N]`. The
/// checker doesn't see that, so a number in the result must be written.
fn learn_lengths(t: &RustTy, e: E, ret: &RustTy, types: &mut HashMap<String, RustTy>) {
    if let (RustTy::Array(t, len), ExprKind::Array(items)) = (t, &e.kind) {
        let is_open = len.parse::<usize>().is_err() && !ret.mentions(len);

        if is_open && !matches!(types.get(len), Some(RustTy::Number(_))) {
            types.insert(len.clone(), RustTy::Number(items.len().to_string()));
        }

        if let Some(first) = items.first() {
            learn_lengths(t, first, ret, types);
        }
    }
}
/// A part of a type that keeps it from having a Rust derive.
fn first_without_twin(t: &RustTy, crates: &Crates) -> Option<RustTy> {
    let lacks = match t {
        RustTy::Core(_) | RustTy::Ref(..) => true,
        RustTy::Named(n, _) => crates.types.get(n).is_some_and(|t| t.lifetimes > 0),
        _ => false,
    };

    if lacks {
        return Some(t.clone());
    }

    t.parts().into_iter().find_map(|t| first_without_twin(t, crates))
}
/// The result of a call as Rust returns it.
fn raw(f: &RustFn) -> RustFn {
    RustFn { ret: RustTy::Core(Ty::Unit), generics: vec![], ..f.clone() }
}
/// The items that Rust lends or makes one at a time, and what to loop over.
pub(super) fn lent_items(e: &Expr) -> Option<(Expr, RustTy)> {
    let item = match e.from_rust()? {
        RustTy::Iter(t) => (**t).clone(),
        RustTy::Ref(false, t) => match &**t {
            RustTy::Vec(t) | RustTy::Slice(t) | RustTy::Array(t, _) => RustTy::Ref(false, t.clone()),
            _ => return None,
        },
        _ => return None,
    };

    let x = match &e.kind {
        Kind::Rust(f, xs) => ex(Kind::Rust(bx(raw(f)), xs.clone()), e.ty.clone(), &e.span),
        Kind::FromRust(_, x) => (**x).clone(),
        _ => return None,
    };

    Some((x, item))
}
/// Can Rust leave an empty value in its place while this one changes?
fn has_default(t: &RustTy) -> bool {
    match t {
        RustTy::Text(Text::String | Text::PathBuf | Text::OsString) => true,
        RustTy::Vec(_) | RustTy::Map(..) | RustTy::Option(_) | RustTy::Prim(_) => true,
        RustTy::Tuple(ts) => ts.iter().all(has_default),
        _ => false,
    }
}
/// A list seen through a borrow holds borrows. This place starts at a variable
/// that owns the list, so its parts are owned too.
fn own_parts(e: &mut Expr) {
    match &mut e.kind {
        Kind::Index(b, _) => {
            own_parts(b);

            if let Ty::Vector(t) = b.ty.strip() {
                e.ty = (**t).clone();
            }
        }
        Kind::Field(b, ..) => own_parts(b),
        Kind::Deref(b) => {
            own_parts(b);

            if !matches!(b.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                *e = (**b).clone();
            }
        }
        _ => {}
    }
}
/// Is this a part of a Rust value that Nozomi has a copy of?
pub(super) fn starts_in_rust(e: &mut Expr) -> bool {
    match &start(e).kind {
        Kind::FromRust(..) => true,
        Kind::Rust(f, _) => matches!(&f.ret, RustTy::Ref(true, t) if !t.is_same()),
        _ => false,
    }
}
/// What a place like `x.name[2]` starts at.
fn start(e: &mut Expr) -> &mut Expr {
    if !matches!(e.kind, Kind::Field(..) | Kind::Index(..) | Kind::Deref(_) | Kind::Ref(_) | Kind::RefMut(_)) {
        return e;
    }

    match &mut e.kind {
        Kind::Field(b, ..) | Kind::Index(b, _) | Kind::Deref(b) | Kind::Ref(b) | Kind::RefMut(b) => start(b),
        _ => unreachable!(),
    }
}

impl<'a> Lowerer<'a> {
    /// Is this Rust type that Nozomi type, borrowed or not?
    fn is_type(&mut self, t: &RustTy, is: &Ty, span: &Span) -> bool {
        // `plain` makes a type part of the program, so only for one that fits.
        could_be(t, is) && self.plain(t, span) == *is
    }

    /// The Nozomi type for a Rust one, without borrows.
    pub(super) fn plain(&mut self, t: &RustTy, span: &Span) -> Ty {
        match t {
            RustTy::Unit => Ty::Unit,
            RustTy::Prim(n) => self.named(n, vec![]),
            RustTy::Text(_) => Ty::Str,
            RustTy::Vec(t) | RustTy::Slice(t) | RustTy::Array(t, _) | RustTy::Iter(t) => vector(self.plain(t, span)),
            RustTy::Option(t) => option(self.plain(t, span)),
            RustTy::Result(a, b) => Ty::Result(bx(self.plain(a, span)), bx(self.plain(b, span))),
            RustTy::Map(k, v) => {
                let (k, v) = (self.plain(k, span), self.plain(v, span));
                self.filled_map(k, v)
            }
            RustTy::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.plain(t, span)).collect()),
            RustTy::Box(t) | RustTy::Impl(t) | RustTy::Ref(_, t) => self.plain(t, span),
            RustTy::Number(n) => Ty::Named(n.clone(), vec![]),
            RustTy::Range(t) | RustTy::AnyRange(t) => Ty::Range(bx(self.plain(t, span))),
            RustTy::Fn(ps, r, _) => {
                let ps = ps.iter().map(|p| self.taken(p, span)).collect();
                Ty::Fn(ps, bx(self.plain(r, span)))
            }
            RustTy::Error => Ty::Error,
            RustTy::Named(n, args) => {
                args.iter().for_each(|t| drop(self.plain(t, span)));
                self.named(n, args.iter().map(RustTy::exactly).collect())
            }
            RustTy::Set(n, t) => {
                let item = self.plain(t, span);
                self.filled_map(item.clone(), Ty::Unit);
                self.named(n, vec![item])
            }
            RustTy::Core(t) => t.clone(),
            RustTy::Twin(t) => {
                self.need_twin(t);
                t.clone()
            }
            t if t.was_unnamed() => t.exactly(),
            RustTy::Assoc(name, _) => {
                let name = name.rsplit('.').next().unwrap_or_default();
                self.error("annotation-needed", span, format!("the `{name}` of this Rust call isn't known")).help =
                    Some("annotate the binding its result goes into".into());
                Ty::Unit
            }
            RustTy::Param(p) => {
                let e = self.error("annotation-needed", span, format!("the type `{p}` of this Rust call isn't known"));
                e.help = Some("annotate the binding its result goes into".into());
                Ty::Unit
            }
        }
    }

    /// Rust will see values of this type, which has a Rust derive.
    pub(super) fn need_twin(&mut self, t: &Ty) {
        let Ty::Named(n, _) = t else { return };

        if !self.twins.insert(t.clone()) {
            return;
        }

        if self.crates.is_hidden(t) {
            return;
        }

        let span = self.crates.derives[n].span.clone();
        let fields: Vec<Field> = self.variants(t).into_iter().flat_map(|v| v.fields).collect();

        for f in fields {
            let seen = self.crates.inside(&f.ty);

            let lacks = match first_without_twin(&seen, self.crates) {
                Some(RustTy::Core(t)) => format!("`{t}` in its field `{}` has none", f.name),
                Some(_) => format!("its field `{}` holds a borrow", f.name),
                None => {
                    self.plain(&seen, &span);
                    continue;
                }
            };

            self.error("missing-impl", &span, format!("`{t}` has a Rust derive, but {lacks}"));
        }
    }
    /// The Rust types in this one have twins of the program's types.
    pub(super) fn need_twins_in(&mut self, args: &[Ty]) {
        if !self.crates.derives.is_empty() {
            for t in args {
                self.plain(&self.crates.inside(t), &(0..0));
            }
        }
    }

    /// A Map that a `HashMap` turns into: the backend fills it with `insert`.
    fn filled_map(&mut self, k: Ty, v: Ty) -> Ty {
        let core = crate::link::CORE_MAP;
        let ty = self.named("Map", vec![k.clone(), v.clone()]);
        let of = Ty::Named(core.into(), vec![k.clone(), v.clone()]);

        if !self.filled.contains_key(&of) {
            let def =
                self.t.methods[core].iter().find(|(d, _)| d.name == "insert").expect("a method of the core Map").0;
            let (insert, ..) = self.instance(def, Some(core.into()), None, vec![of.clone(), k, v], None);
            self.filled.insert(of, insert);
        }

        ty
    }

    /// The type of a value that comes from Rust. Text and lists are copied out
    /// of a borrow; other values stay borrowed.
    pub(super) fn taken(&mut self, t: &RustTy, span: &Span) -> Ty {
        let inside = if let RustTy::Ref(_, t) = t { t } else { t };

        if inside.was_unnamed() {
            self.error("unsupported", span, "the type of this value from Rust has no name, so it can't be used here");
            return Ty::Unit;
        }

        match t {
            RustTy::Ref(m, t) => match RustTy::behind(*m, t) {
                RustTy::Ref(m, t) => match &*t {
                    RustTy::Vec(t) | RustTy::Slice(t) | RustTy::Array(t, _) => {
                        vector(self.taken(&RustTy::Ref(false, t.clone()), span))
                    }
                    RustTy::Box(t) => self.taken(&RustTy::Ref(m, t.clone()), span),
                    t @ (RustTy::Named(..) | RustTy::Core(_)) => {
                        let t = self.plain(t, span);

                        if m {
                            Ty::RefMut(bx(t))
                        } else {
                            t.by_ref()
                        }
                    }
                    RustTy::Set(..) => {
                        self.unsupported(span, "a borrowed Rust Set as a result");
                        Ty::Unit
                    }
                    RustTy::Map(k, v) => {
                        let one = |s: &mut Self, t: &RustTy| s.taken(&RustTy::Ref(false, t.clone().boxed()), span);
                        let (k, v) = (one(self, k), one(self, v));

                        if matches!(k, Ty::Ref(_)) || matches!(v, Ty::Ref(_)) {
                            self.unsupported(span, "a borrowed `HashMap` with Rust values in it");
                        }

                        self.filled_map(k, v)
                    }
                    t @ RustTy::Prim(_) if m => Ty::RefMut(bx(self.plain(t, span))),
                    t => self.plain(t, span),
                },
                t => self.taken(&t, span),
            },
            RustTy::Vec(t) | RustTy::Slice(t) | RustTy::Array(t, _) | RustTy::Iter(t) => vector(self.taken(t, span)),
            RustTy::Option(t) => option(self.taken(t, span)),
            RustTy::Result(a, b) => Ty::Result(bx(self.taken(a, span)), bx(self.taken(b, span))),
            RustTy::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.taken(t, span)).collect()),
            RustTy::Box(t) | RustTy::Impl(t) => self.taken(t, span),
            RustTy::Fn(ps, r, _) => {
                let ps = ps.iter().map(|p| {
                    if p.any(&|t| matches!(t, RustTy::Ref(true, t) if !t.is_same())) {
                        self.unsupported(span, "a function from Rust that changes text or a list");
                    }

                    let t = self.plain(p, span);

                    match p {
                        RustTy::Ref(true, _) => Ty::RefMut(bx(t)),
                        p if p.holds_borrow() => t.by_ref(),
                        _ => t,
                    }
                });
                let ps = ps.collect();
                Ty::Fn(ps, bx(self.taken(r, span)))
            }
            t => self.plain(t, span),
        }
    }

    /// An argument for a parameter of this type.
    fn given(&mut self, a: &Arg<'a>, t: &RustTy, span: &Span) -> Expr {
        match t {
            RustTy::Ref(_, f) | RustTy::Box(f) if matches!(**f, RustTy::Fn(..)) => self.given(a, f, span),
            t if t.lends_copies() => {
                self.unsupported(span, "a Rust function that takes borrows of texts or lists in a list");
                unit(span)
            }
            RustTy::Ref(true, t) => {
                if let RustTy::Set(..) = &**t {
                    self.unsupported(span, "a Rust function that changes a Set");
                }

                if let RustTy::Map(..) = &**t {
                    self.unsupported(span, "a Rust function that changes a `HashMap`");
                }

                let x = self.arg(a, None);

                if !matches!(x.kind, Kind::RefMut(_)) && !matches!(x.ty, Ty::RefMut(_)) {
                    let e = self.error("missing-mut-borrow", &x.span, "this Rust function changes this argument");
                    e.help = Some("say so at the call: write `&mut` before it".into());
                    e.fix = Fix::insert(Applies::Machine, x.span.start, "&mut ");
                }

                // `link sink text` for a `sink: &mut Sink` changes what `sink` leads to.
                let leads_on = is_place(&x) && !matches!(x.kind, Kind::FromRust(..)) && matches!(x.ty, Ty::RefMut(_));

                if leads_on {
                    self.borrow_mut(x)
                } else {
                    self.mut_of_value(x)
                }
            }
            RustTy::Fn(_, ret, _) => {
                if ret.holds_borrow() {
                    self.unsupported(span, "a function that returns a borrow to Rust");
                }

                let want = self.plain(t, span);
                self.arg(a, Some(&want))
            }
            t if t.holds_borrow() => {
                let want = self.plain(t, span);
                // `Some &texts` stays a borrow of them.
                let held = match a {
                    Arg::Ast(e) if is_made_here(e) => Some(self.held_type(e)).filter(|t| self.holds(t)),
                    _ => None,
                };
                let x = self.arg(a, Some(held.as_ref().unwrap_or(&want)));
                // A list of borrowed values is lent as it is.
                let x = self.borrow(x);

                if !lends_as(x.ty.strip(), &want) {
                    return self.own_as(x, &want.by_ref());
                }

                x
            }
            t => {
                let want = self.plain(t, span);
                self.arg_as(a, &want)
            }
        }
    }

    pub(super) fn call_rust(
        &mut self,
        def: &'a FnDef,
        owner: Option<Owner>,
        recv: Option<Expr>,
        args: Args<'a>,
        hint: Option<Ty>,
        span: &Span,
    ) -> Expr {
        let full = owner.as_ref().map_or(def.name.clone(), |of| format!("{}.{}", of.name, def.name));
        let all = &self.crates.fns[&full];
        // What the type parameters are.
        let check::Ty::Fn(ps, r) = self.t.fns[&(def as *const _)].clone() else { unreachable!() };
        let mut actual: Vec<Ty> = recv.iter().map(|r| r.ty.strip().clone()).collect();

        for (_, a) in &args {
            actual.push(self.arg_type(a));
        }

        let mut subst = Subst::default();

        for (p, a) in ps.iter().zip(&actual) {
            self.learn(&p.ty, a, &mut subst);
        }

        if let (Some(t), Some(of)) = (self.t.self_types.get(&(def as *const _)), owner.and_then(|of| of.ty)) {
            self.learn(t, &of, &mut subst);
        }

        if let Some(h) = &hint {
            self.learn(&r, h, &mut subst);
        }

        let known: Vec<(String, Ty)> =
            subst.params.iter().map(|(id, t)| (self.t.params[*id as usize].0.clone(), t.clone())).collect();
        let f = match all.as_slice() {
            [one] => one,
            many => {
                // The one whose parameter takes this argument.
                let given = actual.first().cloned().unwrap_or(Ty::Unit);
                let fits = many.iter().find(|f| self.plain(&f.params[0], span) == given);
                let Some(f) = fits else {
                    self.error("missing-impl", span, format!("`{full}` has no version for this argument"));
                    return unit(span);
                };
                f
            }
        };

        let mut types: HashMap<String, RustTy> = known
            .iter()
            .map(|(name, t)| {
                let own = f.generics.iter().find(|g| g.name == *name);

                if let (Ty::Fn(..), Some(shape)) = (t, own.and_then(|g| g.function.as_ref())) {
                    return (name.clone(), shape.clone());
                }

                // Rust does nothing with such a value itself, so it can have
                // Nozomi's own, without a copy.
                let is_inside = |t: &RustTy| t.any(&|t| matches!(t, RustTy::Named(..)) && t.mentions(name));
                let is_free = own.is_some_and(|g| g.is_free) && !f.params.iter().chain([&f.ret]).any(is_inside);

                if is_free && !self.crates.inside(t).holds_borrow() {
                    return (name.clone(), RustTy::Core(t.clone()));
                }

                let t = match (own.map(|g| g.text), self.crates.inside(t)) {
                    (Some(TextAs::Borrowed), RustTy::Text(_)) => RustTy::Ref(false, RustTy::Text(Text::Str).boxed()),
                    (Some(TextAs::Unsized), RustTy::Text(_)) => RustTy::Text(Text::Str),
                    (Some(TextAs::Unsized), RustTy::Vec(t)) => RustTy::Slice(t),
                    (_, t) => t,
                };

                (name.clone(), t)
            })
            .collect();
        let skipped = f.params.len() - args.len();

        for ((_, a), t) in args.iter().zip(&f.params[skipped..]) {
            if let Arg::Ast(e) = a {
                learn_lengths(t, e, &f.ret, &mut types);
            }
        }

        // `[a, b]` is an array for a trait that a `Vec` doesn't have, and an
        // empty one, whose items have no type, is `()`.
        let mut args = args;

        for ((_, a), t) in args.iter_mut().zip(&f.params[skipped..]) {
            let RustTy::Param(name) = t else { continue };
            let Some(RustTy::Vec(item)) =
                types.get(name).filter(|_| f.generics.iter().any(|g| g.name == *name && g.is_array))
            else {
                continue;
            };
            let items = if let Arg::Ast(e) = a { Some(*e) } else { None };

            match items.map(|e| &e.kind) {
                Some(ExprKind::Array(items)) if items.is_empty() => {
                    types.insert(name.clone(), RustTy::Unit);
                    *a = Arg::Core(unit(span));
                }
                Some(ExprKind::Array(items)) => {
                    let array = RustTy::Array(item.clone(), items.len().to_string());
                    types.insert(name.clone(), array);
                }
                _ => {
                    let e =
                        self.error("missing-impl", span, "this Rust function takes a list only if it is written out");
                    e.help = Some("write the items in the call, as in `[a, b]`".into());
                }
            }
        }

        let filled = |t: &RustTy| self.crates.settled(&t.with(&types));

        let path = match &f.path {
            Path::Method(of, tr, name) => {
                let tr = tr.as_ref().map(|(p, ts)| (p.clone(), ts.iter().map(|t| filled(t)).collect()));
                Path::Method(filled(of), tr, name.clone())
            }
            p => p.clone(),
        };

        let params: Vec<RustTy> = f.params.iter().map(filled).collect();
        let ret = filled(&f.ret);
        let of = if let Path::Method(of, ..) = &path { Some(of) } else { None };

        if let Some(n) = params.iter().chain([&ret]).chain(of).find_map(|t| self.unknown_number(t)) {
            let e = self.error(
                "annotation-needed",
                span,
                format!("the number `{n}` in a type of this Rust call isn't known"),
            );
            e.help = Some("write the type of an argument or the result, as in `let m: Matrix<f64, 3> = …`".into());
            return unit(span);
        }

        let mut xs = Vec::new();
        let mut rest = params.iter();

        if let Some(recv) = recv {
            let t = rest.next().expect("a method has a receiver");
            xs.push(match def.receiver {
                Some(Receiver::RefMut) => self.borrow_mut(recv),
                Some(Receiver::Ref) => self.borrow(recv),
                _ => {
                    let t = self.plain(t, span);
                    self.own_as(recv, &t)
                }
            });
        }

        for ((_, a), t) in args.iter().zip(rest) {
            if let RustTy::Core(Ty::Fn(..)) = t {
                self.unsupported(span, "a function for this Rust parameter, whose type Rust leaves open");
                return unit(span);
            }

            xs.push(self.given(a, t, span));
        }

        let ty = self.taken(&ret, span);
        let call = RustFn { path, params, ret, ..f.clone() };
        ex(Kind::Rust(bx(call), xs), ty, span)
    }

    /// A number in this type that nothing says yet: the `N` of a `[T; N]`.
    fn unknown_number(&self, t: &RustTy) -> Option<String> {
        match t {
            RustTy::Array(_, len) if len.parse::<usize>().is_err() => return Some(len.clone()),
            RustTy::Named(n, args) => {
                let numbers = &self.crates.types.get(n)?.numbers;
                let unknown = args.iter().zip(numbers).find(|(t, is)| **is && !matches!(t, RustTy::Number(_)));

                if let Some((t, _)) = unknown {
                    return Some(if let RustTy::Param(p) = t { p.clone() } else { "N".into() });
                }
            }
            _ => {}
        }

        t.parts().into_iter().find_map(|t| self.unknown_number(t))
    }

    /// The version of a method that this Rust type has: `deref` of a
    /// `Matrix<f64, 2>`, and of a `Matrix<f64, 3>`.
    fn rust_version(&mut self, n: &str, name: &str, of: &Ty) -> Option<&'a FnDef> {
        let of = Some(self.crates.inside(of)).filter(|_| is_rust(of))?;
        let ms = self.t.methods.get(n)?.iter().map(|m| m.0).filter(|d| is_version_of(&d.name, name));
        let fits = ms.filter_map(|d| match &self.crates.fns[&format!("{n}.{}", d.name)][0].path {
            Path::Method(is_for, ..) if is_for.covers(&of) => Some((is_for.params(), d)),
            _ => None,
        });
        // The one that says most about the type, as in the checker.
        fits.min_by_key(|f| f.0).map(|f| f.1)
    }

    /// The method that a Rust trait has for this type of the program.
    pub(super) fn trait_impl(&mut self, name: &str, x: &Expr, span: &Span) -> Option<&'a FnDef> {
        let mut best = None;

        for i in 0.. {
            let Some(def) = self.t.free_fns.get(&format!("Rust.({name}).{i}")).copied() else { break };
            let first = self.crates.fns[&def.name][0].params[0].clone();
            let check::Ty::Fn(ps, _) = self.t.fns[&(def as *const _)].clone() else { continue };
            let mut subst = Subst::default();
            self.learn(&ps[0].ty, x.ty.strip(), &mut subst);
            let types = subst.params.iter();
            let types = types.map(|(id, t)| (self.t.params[*id as usize].0.clone(), self.crates.inside(t))).collect();
            let of = self.crates.settled(&first.with(&types));
            // A Vector is a `[u8]`, and no `[u8; N]`.
            let known = !of.any(&|t| matches!(t, RustTy::Param(_))) && self.unknown_number(&of).is_none();
            // `impl<T> Trait for T` comes after one for exactly this type.
            let any = matches!(&first, RustTy::Param(_))
                || matches!(&first, RustTy::Ref(_, t) if matches!(**t, RustTy::Param(_)));
            if known && self.is_type(&of, x.ty.strip(), span) && (best.is_none() || !any) {
                best = Some(def);
            }
        }

        best
    }

    // ------------------------------------------------------------- operators

    /// Is there an impl of this operator for these values?
    pub(super) fn has_operator(&mut self, key: &str, args: &[&Expr], span: &Span) -> bool {
        self.rust_impl(key, args, span).is_some()
    }

    /// The impl that takes these values. Rust often has four: `a * b`,
    /// `&a * b`, `a * &b` and `&a * &b`. A variable is lent if one allows it.
    fn rust_impl(&mut self, key: &str, args: &[&Expr], span: &Span) -> Option<&'a FnDef> {
        let mut best: Option<(usize, &'a FnDef)> = None;

        for i in 0.. {
            let Some(def) = self.t.free_fns.get(&format!("Rust.{key}.{i}")).copied() else { break };
            let f = &self.crates.fns[&def.name][0];
            let check::Ty::Fn(ps, _) = self.t.fns[&(def as *const _)].clone() else { continue };
            let mut subst = Subst::default();

            for (p, a) in ps.iter().zip(args) {
                self.learn(&p.ty, &a.ty, &mut subst);
            }

            let types = subst.params.iter();
            let types = types.map(|(id, t)| (self.t.params[*id as usize].0.clone(), self.crates.inside(t))).collect();
            let params: Vec<RustTy> = f.params.iter().map(|p| self.crates.settled(&p.with(&types))).collect();
            let known = |t: &RustTy| !t.any(&|t| matches!(t, RustTy::Param(_)));
            let fits = params.iter().zip(args).all(|(p, a)| known(p) && self.is_type(p, a.ty.strip(), span));

            if !fits || params.len() != args.len() {
                continue;
            }

            let wrong = params.iter().zip(args).filter(|(p, a)| {
                let lent = !self.is_copy(a.ty.strip()) && (matches!(a.ty, Ty::Ref(_) | Ty::RefMut(_)) || is_place(a));
                lent != matches!(p, RustTy::Ref(..))
            });
            let wrong = wrong.count();

            if best.is_none_or(|b| wrong < b.0) {
                best = Some((wrong, def));
            }
        }

        best.map(|b| b.1)
    }

    pub(super) fn rust_operator(&mut self, key: &str, args: Vec<Expr>, span: &Span) -> Expr {
        let Some(def) = self.rust_impl(key, &args.iter().collect::<Vec<_>>(), span) else {
            self.unsupported(span, "this operator on a Rust type");
            return unit(span);
        };
        let args = args.into_iter().map(|a| (None, Arg::Core(a))).collect();
        self.call_rust(def, None, None, args, None, span)
    }

    /// `x[i]` on a Rust value, or the place it names when it will change.
    pub(super) fn rust_index(&mut self, x: Expr, i: Expr, changes: bool, span: &Span) -> Expr {
        if changes {
            let x = self.borrow_mut(x);

            if !self.has_operator(INDEX_MUT, &[&x, &i], span) {
                // The list a `DerefMut` leads to.
                if let Some(list) = self.rust_target(&x, true, span) {
                    if let Ty::Vector(t) = list.ty.clone() {
                        let i = self.own_as(i, &Ty::Int("usize"));
                        return ex(Kind::Index(bx(list), bx(i)), *t, span);
                    }
                }

                self.unsupported(span, "a change through this index");
                return unit(span);
            }

            let place = self.rust_operator(INDEX_MUT, vec![x, i], span);

            if !matches!(place.ty, Ty::RefMut(_)) {
                return place;
            }

            return deref_all(place);
        }

        if !self.has_operator(INDEX, &[&x, &i], span) {
            // The list a `Deref` leads to.
            if let Some(list) = self.rust_target(&x, false, span) {
                if let Ty::Vector(t) = list.ty.clone() {
                    let i = self.own_as(i, &Ty::Int("usize"));
                    return ex(Kind::Std("vector.remove", vec![self.temp_mut(list), i]), *t, span);
                }
            }
        }

        self.rust_operator(INDEX, vec![x, i], span)
    }

    /// An expression whose value will change: `v["a"]` is then a place in `v`.
    pub(super) fn changing(&mut self, e: E<'a>) -> Expr {
        match &e.kind {
            ExprKind::Index(base, i) if is_rust(self.type_of(base).strip()) => {
                let (x, i) = (self.changing(base), self.expr(i, None));
                self.rust_index(x, i, true, &e.span)
            }
            ExprKind::Index(base, i)
                if self.crates.is_used() && matches!(self.type_of(base).strip(), Ty::Vector(_)) =>
            {
                let mut list = self.changing(base);
                let Ty::Vector(t) = list.ty.strip().clone() else { return self.expr(e, None) };

                if !starts_in_rust(&mut list) {
                    return self.expr(e, None);
                }

                let i = self.expr(i, None);
                let i = self.own_as(i, &Ty::Int("usize"));
                ex(Kind::Index(bx(list), bx(i)), *t, &e.span)
            }
            ExprKind::Unary(UnOp::Deref, x) if is_rust(self.type_of(x).strip()) => {
                let x = self.changing(x);
                self.rust_target(&x, true, &e.span).map_or(x, deref_all)
            }
            ExprKind::Field(base, name) if matches!(self.type_of(base).strip(), Ty::Named(..)) => {
                let mut x = self.changing(base);
                let own = self.variants(&x.ty.strip().clone()).iter().any(|v| v.fields.iter().any(|f| f.name == *name));

                if !own {
                    x = self.rust_target(&x, true, &e.span).unwrap_or(x);
                }

                self.member(x, name, e, vec![], None, e, None)
            }
            _ => self.expr(e, None),
        }
    }

    /// What `Deref` makes of a Rust value.
    pub(super) fn rust_target(&mut self, x: &Expr, changes: bool, span: &Span) -> Option<Expr> {
        let Ty::Named(n, _) = x.ty.strip().clone() else { return None };
        let name = if changes { "deref_mut" } else { "deref" };
        let def = self.rust_version(&n, name, x.ty.strip())?;
        Some(self.call_rust(def, Some(n.into()), Some(x.clone()), vec![], None, span))
    }

    /// Does `Deref` lead from this Rust type to a Map?
    pub(super) fn is_map_behind(&mut self, t: &Ty) -> bool {
        let Ty::Named(n, _) = t else { return false };
        let deref = self.crates.fns.get(&format!("{n}.deref")).and_then(|fs| fs.first());
        deref.is_some_and(|f| matches!(&f.ret, RustTy::Ref(_, t) if matches!(**t, RustTy::Map(..) | RustTy::Param(_))))
            && {
                let x = ex(Kind::Todo, t.clone(), &(0..0));
                self.rust_target(&x, false, &(0..0)).is_some_and(|t| matches!(t.ty, Ty::Map(..)))
            }
    }

    pub(super) fn rust_method_changes(&self, t: &Ty, name: &str) -> bool {
        let Ty::Named(n, _) = t.strip() else { return false };
        let ms = self.t.methods.get(n).filter(|_| is_rust(t.strip()));
        ms.is_some_and(|ms| ms.iter().any(|(d, _)| d.name == name && matches!(d.receiver, Some(Receiver::RefMut))))
    }

    /// `x.name` where `name` belongs to the type that `x` derefs to.
    pub(super) fn rust_deref(&mut self, x: &Expr, name: &str, span: &Span) -> Option<Expr> {
        let target = self.rust_target(x, false, span)?;

        let changes = match target.ty.strip() {
            t @ Ty::Named(..) => self.rust_method_changes(t, name),
            t => self.method_changes(t, name),
        };

        if changes {
            self.rust_target(x, true, span)
        } else {
            Some(target)
        }
    }

    // ------------------------------------------------------------- types

    /// The type of a field, or of a part of a variant (`Array.0`).
    fn rust_field_type(&self, of: &Ty, key: &str) -> Option<RustTy> {
        let Ty::Named(n, args) = of else { return None };

        let generics = match (self.structs.get(n), self.enums.get(n)) {
            (Some(s), _) => &s.generics,
            (_, Some(e)) => &e.generics,
            _ => return None,
        };

        let types = generics.iter().cloned().zip(args.iter().map(|t| self.crates.inside(t))).collect();
        Some(self.crates.settled(&self.crates.types.get(n)?.fields.get(key)?.with(&types)))
    }

    pub(super) fn rust_variants(&mut self, t: &Ty) -> Vec<Variant> {
        let Ty::Named(n, _) = t else { return vec![] };

        let shapes: Vec<(String, bool, Vec<String>)> = match (self.structs.get(n), self.enums.get(n)) {
            (Some(s), _) => vec![(n.clone(), true, s.fields.iter().map(|f| f.0.clone()).collect())],
            (_, Some(e)) => e
                .variants
                .iter()
                .map(|v| match &v.payload {
                    VariantPayload::None => (v.name.clone(), false, vec![]),
                    VariantPayload::Tuple(ts) => {
                        (v.name.clone(), false, (0..ts.len()).map(|i| i.to_string()).collect())
                    }
                    VariantPayload::Record(fs) => (v.name.clone(), true, fs.iter().map(|f| f.0.clone()).collect()),
                })
                .collect(),
            _ => vec![],
        };

        let mut out = Vec::new();
        let is_struct = self.structs.contains_key(n);

        for (name, record, fields) in shapes {
            let mut all = Vec::new();

            for f in fields {
                let key = if is_struct { f.clone() } else { format!("{name}.{f}") };

                let ty = match self.rust_field_type(t, &key) {
                    Some(ty) => self.plain(&ty, &(0..0)),
                    None => Ty::Unit,
                };

                all.push(Field { name: f, ty, boxed: false });
            }

            out.push(Variant { name, record, fields: all });
        }

        out
    }

    pub(super) fn rust_field(&mut self, recv: Expr, name: &str, ty: Ty, span: &Span) -> Expr {
        let of = recv.ty.strip().clone();
        let place = ex(Kind::Field(bx(deref_all(recv)), name.to_string()), ty, span);

        match self.rust_field_type(&of, name) {
            Some(t) if !t.is_same() || t.holds_borrow() => {
                let t = RustTy::Ref(false, t.boxed());
                let ty = self.taken(&t, span);
                let place = self.borrow(place);
                ex(Kind::FromRust(t, bx(place)), ty, span)
            }
            _ => place,
        }
    }

    pub(super) fn rust_variant(&mut self, name: &str, args: Args<'a>, ty: Ty, span: &Span) -> Expr {
        let Ty::Named(n, _) = &ty else { return unit(span) };
        let path = Path::Variant(self.crates.inside(&ty), name.to_string());

        if !self.crates.types.contains_key(n) {
            return unit(span);
        }

        let mut params = Vec::new();
        let mut xs = Vec::new();

        for (i, (_, a)) in args.iter().enumerate() {
            let t = self.rust_field_type(&ty, &format!("{name}.{i}")).unwrap_or(RustTy::Unit);
            xs.push(self.given(a, &t, span));
            params.push(t);
        }

        made(path, params, xs, self.crates.inside(&ty), ty, span)
    }

    /// `Point { x: 1, y: 2 }`, or `.Rect { width: 1, height: 2 }`
    pub(super) fn rust_record(
        &mut self,
        variant: Option<&str>,
        fields: &'a [(String, crate::ast::Expr)],
        ty: Ty,
        span: &Span,
    ) -> Expr {
        let Ty::Named(n, _) = &ty else { return unit(span) };
        let key = variant.unwrap_or("");

        if self.crates.types.get(n).is_some_and(|t| t.partial.contains(key)) {
            let e = self.error(
                "private",
                span,
                format!("a `{n}` can't be made from its fields: this program can't use all of them"),
            );
            e.help = Some("call a function of the crate that makes one".into());
            return unit(span);
        }

        let all = self.variants(&ty).into_iter().find(|v| variant.is_none_or(|n| v.name == n));

        for f in all.map(|v| v.fields).unwrap_or_default() {
            if !fields.iter().any(|(n, _)| *n == f.name) {
                self.error("type-mismatch", span, format!("the field `{}` is missing", f.name));
                return unit(span);
            }
        }

        let names = fields.iter().map(|f| f.0.clone()).collect();
        let (params, xs) = self.rust_fields(&ty, variant, fields);
        let of = self.crates.inside(&ty);
        made(Path::Record(of.clone(), variant.map(String::from), names), params, xs, of, ty, span)
    }

    /// `{ point with x: 1 }`
    pub(super) fn rust_update(&mut self, base: Expr, fields: &'a [(String, crate::ast::Expr)], span: &Span) -> Expr {
        let ty = base.ty.clone();
        let (mut params, mut xs) = self.rust_fields(&ty, None, fields);
        let of = self.crates.inside(&ty);
        params.insert(0, of.clone());
        xs.insert(0, base);
        made(Path::Update(fields.iter().map(|f| f.0.clone()).collect()), params, xs, of, ty, span)
    }

    fn rust_fields(
        &mut self,
        of: &Ty,
        variant: Option<&str>,
        fields: &'a [(String, crate::ast::Expr)],
    ) -> (Vec<RustTy>, Vec<Expr>) {
        let mut out = (vec![], vec![]);

        for (name, value) in fields {
            let key = variant.map_or(name.clone(), |v| format!("{v}.{name}"));
            let t = self.rust_field_type(of, &key).unwrap_or(RustTy::Unit);
            out.1.push(self.given(&Arg::Ast(value), &t, &value.span));
            out.0.push(t);
        }

        out
    }

    // ------------------------------------------------------------- changes

    /// The `&mut` of a Rust place whose value Nozomi sees as a copy: text, a
    /// list, a `u128`.
    fn rust_place(&mut self, e: &Expr) -> Option<(Expr, RustTy)> {
        match &e.kind {
            Kind::FromRust(RustTy::Ref(_, t), x) => {
                let Kind::Ref(place) = &x.kind else { return None };

                if starts_in_rust(&mut place.clone()) {
                    return Some((self.rust_place(place)?.0, (**t).clone()));
                }

                self.need_mut(place);
                let ty = Ty::RefMut(place.ty.clone().into());
                Some((ex(Kind::RefMut(place.clone()), ty, &e.span), (**t).clone()))
            }
            Kind::Rust(f, xs) => {
                let RustTy::Ref(true, t) = f.ret.clone() else { return None };

                if t.is_same() {
                    return None;
                }

                // The borrow itself, as Rust returns it.
                Some((ex(Kind::Rust(bx(raw(f)), xs.clone()), Ty::RefMut(bx(e.ty.clone())), &e.span), *t))
            }
            // A part of such a place.
            Kind::Index(list, i) => {
                let (there, RustTy::Vec(t) | RustTy::Slice(t) | RustTy::Array(t, _)) = self.rust_place(list)? else {
                    return None;
                };
                let list = ex(Kind::Deref(bx(there)), Ty::hidden(), &list.span);
                let item = ex(Kind::Index(bx(list), i.clone()), e.ty.clone(), &e.span);
                Some((ex(Kind::RefMut(bx(item)), Ty::RefMut(bx(e.ty.clone())), &e.span), *t))
            }
            Kind::Field(of, name) => {
                let ty = of.ty.strip().clone();
                let t = self.rust_field_type(&ty, name)?;
                let of = ex(Kind::Deref(bx(self.rust_place(of)?.0)), ty, &of.span);
                let part = ex(Kind::Field(bx(of), name.clone()), e.ty.clone(), &e.span);
                Some((ex(Kind::RefMut(bx(part)), Ty::RefMut(bx(e.ty.clone())), &e.span), t))
            }
            Kind::Deref(x) => self.rust_place(x),
            _ => None,
        }
    }

    /// `let lines = &mut card.lines`: the name is one for the place inside the
    /// Rust value, and each use of it is a use of that place.
    pub(super) fn name_in_rust(&mut self, pat: &APat, place: &Expr, value: E<'a>) -> Option<Stmt> {
        let PatKind::Bind { name, .. } = &pat.kind else { return None };

        let is_place = match &place.kind {
            Kind::FromRust(..) | Kind::Index(..) | Kind::Field(..) => match &value.kind {
                ExprKind::Ref { mutable, .. } => *mutable,
                _ => self.is_name_in_rust(value),
            },
            Kind::Rust(..) => true,
            _ => false,
        };

        let (there, t) = self.rust_place(place).filter(|_| is_place)?;
        let is_same = t.is_same();
        let ty = Ty::RefMut(bx(if is_same { self.plain(&t, &place.span) } else { Ty::hidden() }));
        let core = self.declare(name, ty.clone(), false, None);

        if !is_same {
            self.cx.in_rust.insert(core.clone(), t);
        }

        Some(Stmt::Let { pat: Pat::Bind(core, ty, false), value: there, else_: None })
    }
    /// Is this a place inside a Rust value, which Nozomi sees as a copy?
    pub(super) fn is_in_rust(&mut self, e: E<'a>) -> bool {
        self.crates.is_used() && starts_in_rust(&mut self.changing(e))
    }
    fn is_name_in_rust(&self, e: E<'a>) -> bool {
        let ExprKind::Name(n) = &e.kind else { return false };
        matches!(self.lookup(n), Some(Entry::Var(core)) if self.cx.in_rust.contains_key(&core))
    }
    /// What is at a place inside a Rust value that has a name.
    pub(super) fn seen_in_rust(&mut self, core: &str, t: RustTy, span: &Span) -> Expr {
        let ty = self.plain(&t, span);
        let at = ex(Kind::Local(core.into()), self.cx.vars[core].ty.clone(), span);
        let place = self.borrow(ex(Kind::Deref(bx(at)), ty, span));
        let t = RustTy::Ref(false, t.boxed());
        let ty = self.taken(&t, span);
        ex(Kind::FromRust(t, bx(place)), ty, span)
    }

    /// `place = value`, if `place` is such a copy.
    pub(super) fn set_in_rust(&mut self, place: &Expr, value: E<'a>, span: &Span) -> Option<Expr> {
        let (place, t) = self.rust_place(place)?;
        let x = self.given(&Arg::Ast(value), &t, span);
        let params = vec![RustTy::Ref(true, t.clone().boxed()), t];
        Some(made(Path::Set, params, vec![place, x], RustTy::Unit, Ty::Unit, span))
    }

    /// Do something to a place that starts at such a copy: `body` gets the
    /// place with a variable in it, and Rust has the new value afterwards.
    pub(super) fn in_rust(
        &mut self,
        mut place: Expr,
        body: impl FnOnce(&mut Self, Expr) -> Expr,
    ) -> Result<Expr, Expr> {
        let copy = start(&mut place);
        let Some((there, t)) = self.rust_place(copy) else { return Err(place) };
        let span = place.span.clone();

        if t.holds_borrow() || !has_default(&t) {
            self.unsupported(&span, "a change of this part of a Rust value");
            return Ok(unit(&span));
        }

        let name = self.fresh("inside");
        let ty = self.plain(&t, &span);
        self.cx.vars.insert(name.clone(), Var { ty, mutable: true, param: None });
        *start(&mut place) = self.local(&name, &span);
        own_parts(&mut place);
        let body = body(self, place);
        let ty = body.ty.clone();
        Ok(ex(Kind::InRust { name, ty: t, place: bx(there), body: bx(body) }, ty, &span))
    }

    /// The first `&mut` of text or a list inside a Rust value, and which
    /// argument it is.
    pub(super) fn lent_from_rust(&mut self, args: &Args<'a>) -> Option<(usize, Expr)> {
        if !self.crates.is_used() {
            return None;
        }

        args.iter().enumerate().find_map(|(i, (_, a))| {
            let Arg::Ast(e) = a else { return None };

            let expr: E<'a> = match &e.kind {
                ExprKind::Ref { mutable: true, expr } => expr,
                ExprKind::Name(_) if self.is_name_in_rust(e) => e,
                _ => return None,
            };

            let can_be = matches!(self.type_of(expr).strip(), Ty::Str | Ty::Vector(_) | Ty::Map(..));
            let is_there = can_be && self.is_in_rust(expr);
            is_there.then(|| (i, self.changing(expr)))
        })
    }

    /// Does this method change the text, list or Map it is called on?
    pub(super) fn method_changes(&self, t: &Ty, name: &str) -> bool {
        let (own, core) = match t.strip() {
            Ty::Vector(_) => ("Vector", "Vector"),
            Ty::Map(..) => ("Map", crate::link::CORE_MAP),
            Ty::Str => ("String", "String"),
            _ => return false,
        };

        let changes = |n| {
            let ms = self.t.methods.get(n)?;
            Some(matches!(ms.iter().find(|(d, _)| d.name == name)?.0.receiver, Some(Receiver::RefMut)))
        };
        changes(own).or(changes(core)).unwrap_or(false) || check::changes_builtin(own, name)
    }

    /// A pattern for a part of a Rust value that is seen as `seen`.
    pub(super) fn rust_part(
        &mut self,
        p: &APat,
        of: &Ty,
        key: &str,
        f: &Field,
        seen: &Ty,
        through: fn(Ty) -> Ty,
    ) -> Pat {
        let Some(t) = self.rust_field_type(of, key) else { return Pat::Wild };

        if t.is_same() && !t.holds_borrow() {
            return self.part(p, f.ty.clone(), through);
        }

        // A pattern that looks inside works on a copy.
        let owned = matches!(p.kind, PatKind::Bind { .. }) && !matches!(seen, Ty::Ref(_) | Ty::RefMut(_));
        let t = if owned { t } else { RustTy::Ref(false, t.boxed()) };
        let ty = self.taken(&t, &p.span);
        let inner = self.pat(p, &ty);
        Pat::Rust(t, bx(inner))
    }

    /// The items of a Rust iterator.
    pub(super) fn rust_item(&self, t: &Ty) -> Option<RustTy> {
        let Ty::Named(n, _) = t else { return None };
        let next = self.crates.fns.get(&format!("{n}.next"))?.first()?;
        let Path::Method(_, Some((tr, _)), _) = &next.path else { return None };
        let RustTy::Option(item) = self.rust_returns(t, "next")? else { return None };
        (tr == "::std::iter::Iterator").then_some(*item)
    }

    /// The items of a `for` over a Rust collection, and what Rust loops over:
    /// a borrow of it, if it allows that.
    pub(super) fn rust_loop(&mut self, x: Expr, t: &Ty) -> Option<(Expr, RustTy)> {
        if let Some(item) = self.rust_item(t) {
            return Some((self.own_as(x, t), item));
        }

        let (own, lent) = (self.rust_returns(t, ITEM), self.rust_returns(t, LENT_ITEM));

        match (own, lent) {
            (Some(item), None) => Some((self.own_as(x, t), item)),
            (Some(item), _) if !matches!(x.ty, Ty::Ref(_) | Ty::RefMut(_)) => Some((x, item)),
            (_, Some(item)) => Some((self.borrow(x), item)),
            _ => None,
        }
    }

    /// What a method of a Rust type returns.
    fn rust_returns(&self, t: &Ty, method: &str) -> Option<RustTy> {
        let Ty::Named(n, args) = t else { return None };
        let f = self.crates.fns.get(&format!("{n}.{method}"))?.first()?;
        let Path::Method(RustTy::Named(_, names), ..) = &f.path else { return None };

        if names.len() != args.len() {
            return None;
        }

        let types = names
            .iter()
            .zip(args)
            .filter_map(|(n, t)| if let RustTy::Param(p) = n { Some((p.clone(), self.crates.inside(t))) } else { None })
            .collect();
        Some(self.crates.settled(&f.ret.with(&types)))
    }

    /// Can a value of this type be copied with `.clone`? Only a Rust type can
    /// be without it.
    pub(super) fn cloneable(&mut self, t: &Ty, seen: &mut HashSet<Ty>) -> bool {
        match t {
            Ty::Named(n, args) if is_rust(t) => match (near(t), self.crates.types.get(n)) {
                (Some(near), _) => !has_unnamed(t) && self.cloneable(&near, seen),
                (_, Some(of)) => of.clone && of.clone_if.iter().zip(args).all(|(c, t)| !c || self.cloneable(t, seen)),
                _ => false,
            },
            Ty::Named(..) => {
                if !seen.insert(t.clone()) {
                    return true;
                }

                let fields: Vec<Ty> = self.variants(t).into_iter().flat_map(|v| v.fields).map(|f| f.ty).collect();
                fields.iter().all(|f| self.cloneable(f, seen))
            }
            Ty::Vector(t) | Ty::Option(t) => self.cloneable(t, seen),
            Ty::Map(a, b) | Ty::Result(a, b) => self.cloneable(a, seen) && self.cloneable(b, seen),
            Ty::Tuple(ts) => ts.iter().all(|t| self.cloneable(t, seen)),
            Ty::RefMut(_) | Ty::Stored(_) | Ty::Future(_) | Ty::Tasks(_) => false,
            _ => true,
        }
    }
    /// Has it, or something in it, an `impl Drop` and no `impl Clone`?
    pub(super) fn is_single(&mut self, t: &Ty, seen: &mut HashSet<Ty>) -> bool {
        match t {
            Ty::Named(..) if !seen.insert(t.clone()) || self.trait_fn(t, "Clone").is_some() => false,
            Ty::Named(..) if self.trait_fn(t, "Drop").is_some() => true,
            Ty::Named(..) => {
                let fields: Vec<Ty> = self.variants(t).into_iter().flat_map(|v| v.fields).map(|f| f.ty).collect();
                fields.iter().any(|f| self.is_single(f, seen))
            }
            Ty::Vector(t) | Ty::Option(t) => self.is_single(t, seen),
            Ty::Map(a, b) | Ty::Result(a, b) => self.is_single(a, seen) || self.is_single(b, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.is_single(t, seen)),
            _ => false,
        }
    }
}

/// Can this be that type, judging by the names of Rust's types in it?
fn could_be(t: &RustTy, is: &Ty) -> bool {
    match (t, is.strip()) {
        (RustTy::Ref(_, t) | RustTy::Box(t) | RustTy::Impl(t), is) => could_be(t, is),
        (RustTy::Named(n, xs), Ty::Named(m, ys)) => {
            n == m && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.exactly() == *y)
        }
        (RustTy::Number(n), Ty::Named(m, _)) => n == m,
        (t, is) => matches!(t, RustTy::Named(..)) == is_rust(is),
    }
}

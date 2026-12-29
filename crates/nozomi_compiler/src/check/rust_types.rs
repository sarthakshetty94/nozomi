//! Operators and `Deref` on the types of Rust crates.

use super::module::few;
use super::*;

/// The impl of an operator: what it takes and returns.
pub(super) struct Operator {
    takes: Vec<Ty>,
    ret: Ty,
    /// What has to be known about its types.
    waits: Vec<Deferred>,
}

/// What Nozomi calls this trait of Rust's library.
fn own_name(tr: &str) -> &str {
    match tr {
        "PartialEq" => "Eq",
        "PartialOrd" => "Ord",
        _ => tr,
    }
}

/// The types that Rust has one of its own for.
const RUST_HAS: [&str; 6] = ["String", "Vector", "Option", "Result", "Map", "Range"];

/// Is a type of the kind an impl is for?
#[derive(PartialEq)]
enum Fits {
    Yes,
    No,
    /// Not known yet.
    Maybe,
}

impl<'a> Checker<'a> {
    pub(super) fn is_rust(&self, t: &Ty) -> bool {
        matches!(self.resolve(t), Ty::Con(n, _) if n.starts_with("Rust."))
    }

    /// `false` if this type surely lacks a trait that a Rust function asks for.
    /// `asked` are the questions that lead to this one.
    pub(super) fn may_have(&self, t: &Ty, tr: &str, asked: &mut Vec<(Ty, String)>) -> bool {
        let t = self.resolve(t);

        let Some(all) = self.rust_traits.and_then(|traits| traits.get(tr)) else {
            return !is_of_std(tr) || self.may_have_of_std(&t, crate::link::short_name(tr));
        };
        let question = (t, tr.to_string());

        if asked.contains(&question) {
            return false;
        }

        asked.push(question.clone());
        let has = !self.is_our_own(&question.0) || all.iter().any(|of| self.may_be(&question.0, of, asked));
        asked.pop();
        // `rustdoc` can hide the impls for longer tuples.
        let is_listed =
            |n: usize| all.iter().any(|of| matches!(of, Having::Type(name, _) if *name == format!("({n})")));
        has || matches!(&question.0, Ty::Tuple(ts) if !is_listed(ts.len()))
    }

    /// Could an impl for `of` be for this type?
    fn may_be(&self, t: &Ty, of: &Having, asked: &mut Vec<(Ty, String)>) -> bool {
        let t = self.resolve(t);

        let (name, needs) = match of {
            Having::With(traits) => return traits.iter().all(|tr| self.may_have(&t, tr, asked)),
            Having::Type(name, needs) => (name, needs),
        };

        if !self.is_our_own(&t) {
            return true;
        }

        let (is_it, parts) = match &t {
            Ty::Con(n, parts) => (n == name || *name == "HashSet" && self.set.as_ref() == Some(n), parts),
            Ty::Tuple(parts) => (*name == format!("({})", parts.len()), parts),
            _ => return true,
        };
        is_it && parts.iter().zip(needs).all(|(t, of)| self.may_be(t, of, asked))
    }

    /// Is it known which traits of a crate this type has? Not for a type of a crate, or
    /// one with a Rust derive, which can give it several.
    fn is_our_own(&self, t: &Ty) -> bool {
        match t {
            Ty::Tuple(_) => true,
            Ty::Con(n, _) if n.starts_with("Rust.") => false,
            Ty::Con(n, _) if self.structs.contains_key(n) || self.enums.contains_key(n) => !self.has_rust_derive(n),
            Ty::Con(n, _) => is_scalar(n) || RUST_HAS.contains(&n.as_str()),
            _ => false,
        }
    }

    fn has_rust_derive(&self, name: &str) -> bool {
        self.impls.get(name).is_some_and(|all| all.iter().any(|tr| tr.starts_with("Rust.")))
    }

    /// The same for a trait of Rust's library, for the types that are Rust's there too.
    fn may_have_of_std(&self, t: &Ty, tr: &str) -> bool {
        let t = self.resolve(t);

        let (name, parts) = match &t {
            Ty::Con(n, parts) => (n.as_str(), parts),
            Ty::Tuple(parts) => ("()", parts),
            _ => return true,
        };
        let is_float = FLOATS.contains(&name);
        let is_list = matches!(name, "Vector" | "Map") || self.set.as_deref() == Some(name);
        let is_own = is_list || matches!(name, "()" | "String" | "Option" | "Result" | "Range") || is_scalar(name);

        if !is_own {
            // A type of the program has these in Rust only if it has them here.
            let here = own_name(tr);
            let is_same = matches!(here, "Eq" | "Ord" | "Hash") && self.is_our_own(&t);
            return !is_same || self.implements(&t, here) != Some(false);
        }

        let all = || parts.iter().all(|t| self.may_have_of_std(t, tr));

        match tr {
            "Display" | "ToString" => is_scalar(name) || name == "String",
            // Text on its own can be a `&str`, and inside another type it is a `String`.
            "Copy" => {
                let has_text = parts.iter().any(|t| matches!(self.resolve(t), Ty::Con(n, _) if n == "String"));
                !is_list && name != "Range" && !has_text && all()
            }
            "Eq" => !is_float && all(),
            "PartialEq" => all(),
            "PartialOrd" => (name == "Vector" || !is_list) && name != "Range" && all(),
            "Hash" => !is_float && (name == "Vector" || !is_list) && all(),
            "Ord" => !is_float && (name == "Vector" || !is_list) && name != "Range" && all(),
            "Fn" | "FnMut" | "FnOnce" => false,
            "Iterator" => name == "Range",
            "IntoIterator" => is_list || matches!(name, "Option" | "Result" | "Range"),
            _ => true,
        }
    }

    /// What a Rust function asks of two types together.
    pub(super) fn rust_relation(&mut self, t: &Ty, tr: &str, other: &Ty, span: &Span) {
        let is_fine = if tr == "Borrow" { self.may_be_same(t, other) } else { self.may_add_up(t, other) };

        if is_fine {
            return;
        }

        let is_number =
            |t: &Ty| matches!(self.resolve(t), Ty::Con(n, _) if is_scalar(&n) && n != "bool" && n != "char");
        let are_numbers = is_number(t) && is_number(other);
        let [t, other] = [t, other].map(|t| self.show(t));

        if tr == "Borrow" {
            let e = self.error("type-mismatch", span, format!("expected `{other}`, found `{t}`"));
            e.label = Some(format!("this looks for a `{t}` where each one is a `{other}`"));
            return;
        }

        let how = if tr == "Sum" { "adding" } else { "multiplying" };
        let message = format!("{how} items of type `{other}` can't give a `{t}`");
        let help = match are_numbers {
            true => format!("the total has the type of the items: make each one a `{t}` first"),
            false => "this works for numbers".into(),
        };
        self.error("missing-impl", span, message).help = Some(help);
    }

    /// `false` if these surely are two types.
    fn may_be_same(&self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));

        match (&a, &b) {
            _ if !self.is_our_own(&a) || !self.is_our_own(&b) => true,
            (Ty::Con(n, xs), Ty::Con(m, ys)) => n == m && xs.iter().zip(ys).all(|(x, y)| self.may_be_same(x, y)),
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.may_be_same(x, y))
            }
            _ => false,
        }
    }

    /// `false` if Rust surely can't add up or multiply these items to such a total.
    fn may_add_up(&self, total: &Ty, item: &Ty) -> bool {
        let (total, item) = (self.resolve(total), self.resolve(item));

        match (&total, &item) {
            _ if !self.is_our_own(&total) || !self.is_our_own(&item) => true,
            // The first `None` or `Err` is the total.
            (Ty::Con(n, xs), Ty::Con(m, ys)) if n == m && matches!(n.as_str(), "Option" | "Result") => {
                self.may_add_up(&xs[0], &ys[0])
            }
            (Ty::Con(n, _), Ty::Con(m, _)) => n == m && (is_int(&total) || FLOATS.contains(&n.as_str())),
            _ => false,
        }
    }

    pub(super) fn no_rust_trait(&mut self, t: &Ty, tr: &str, span: &Span) {
        let (shown, short) = (self.show(t), crate::link::short_name(tr));
        let lacks = self.first_without_derive(t);
        let here = own_name(short);
        let is_fixed = |name: &String| {
            let has_it = self.impls.get(name).is_some_and(|all| all.iter().any(|t| t == here));
            has_it || self.structs.get(name).is_some_and(|s| s.is_library)
        };
        let all = self.rust_traits.filter(|_| tr.contains('<')).and_then(|traits| traits.get(tr));
        let mut takes: Vec<String> = all.into_iter().flatten().filter_map(taken).collect();
        // Text comes first, and the types of the crate come last.
        takes.sort_by_key(|n| (n != "String", !is_scalar(n), n.starts_with('('), n.clone()));
        takes.dedup();
        let takes: Vec<String> = takes.iter().map(|n| format!("`{n}`")).collect();
        let lacks = lacks.filter(|name| !is_of_std(tr) || DERIVABLE.contains(&here) && !is_fixed(name));
        let e = self.error(
            "missing-impl",
            span,
            format!("`{shown}` doesn't implement `{short}`, which this Rust function needs"),
        );
        e.help = match lacks {
            Some(name) if !is_of_std(tr) => Some(format!(
                "if a crate has a derive for `{short}`, add it to `{name}`: `deriving Rust.<crate>.{short}`"
            )),
            Some(name) => Some(format!("add it to `{name}`: `deriving {here}`")),
            None if !takes.is_empty() => Some(format!("it takes {}", few(&takes))),
            None => None,
        };
    }

    /// A type of the program in this one that has no Rust derive.
    fn first_without_derive(&self, t: &Ty) -> Option<String> {
        let (Ty::Con(_, parts) | Ty::Tuple(parts)) = self.resolve(t) else { return None };

        match self.resolve(t) {
            Ty::Con(n, _) if RUST_HAS.contains(&n.as_str()) => parts.iter().find_map(|t| self.first_without_derive(t)),
            Ty::Con(n, _) if self.structs.contains_key(&n) || self.enums.contains_key(&n) => {
                (!self.has_rust_derive(&n)).then_some(n)
            }
            _ => parts.iter().find_map(|t| self.first_without_derive(t)),
        }
    }

    pub(super) fn is_open(&self, t: &Ty) -> bool {
        matches!(self.resolve(t), Ty::Var(_))
    }

    /// Could these be the same type, once everything is known?
    pub(super) fn could_be(&self, a: &Ty, b: &Ty) -> bool {
        match (self.resolve(a), self.resolve(b)) {
            (Ty::Error, _) | (_, Ty::Error) => true,
            (Ty::Var(x), Ty::Var(y)) => {
                Self::join_kinds(self.vars[x as usize].kind, self.vars[y as usize].kind).is_some()
            }
            (Ty::Var(x), t) | (t, Ty::Var(x)) => Self::kind_accepts(self.vars[x as usize].kind, &t),
            (Ty::Con(n, xs), Ty::Con(m, ys)) => {
                n == m && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| self.could_be(x, y))
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| self.could_be(x, y))
            }
            (a, b) => a == b,
        }
    }

    /// The impls of an operator that take these values: what each takes, and
    /// what it returns. Those that only differ in what they borrow are one.
    pub(super) fn rust_impls(&mut self, key: &str, given: &[Ty], span: &Span) -> Vec<Operator> {
        let mut out: Vec<Operator> = Vec::new();

        for id in self.operators.get(key).cloned().unwrap_or_default() {
            let before = self.deferred.len();
            let Ty::Fn(params, ret) = self.node_scheme_ty(id, span) else { continue };
            let waits = self.deferred.split_off(before);
            let takes: Vec<Ty> = params.into_iter().map(|p| p.ty).collect();
            let fits = takes.len() == given.len() && takes.iter().zip(given).all(|(a, b)| self.could_be(a, b));
            let shown = |c: &Self, ts: &[Ty]| ts.iter().map(|t| c.show(t)).collect::<Vec<_>>();

            if fits && !out.iter().any(|o| shown(self, &o.takes) == shown(self, &takes)) {
                out.push(Operator { takes, ret: *ret, waits });
            }
        }

        out
    }

    /// The type of an operator on Rust values: the impl for them says.
    pub(super) fn rust_operator(&mut self, key: &str, given: &[Ty], span: &Span) -> Ty {
        if given.iter().any(|t| self.is_open(t)) {
            self.solve(false);
        }

        let mut fits = self.rust_impls(key, given, span);
        // A generic impl comes after one for exactly this type.
        let exact = fits.iter().position(|f| !f.takes.iter().any(|t| self.is_open(t))).unwrap_or(0);
        let open = given.iter().any(|t| self.is_open(t));

        if fits.is_empty() || open && fits.len() > 1 {
            let shown = |ts: &[Ty], i: usize| ts.get(i).map(|t| format!("`{}`", self.show(t))).unwrap_or_default();
            let op = if key == INDEX { "[…]" } else { key.trim_end_matches('x') };

            let (code, message, help) = if fits.is_empty() {
                let values = if given.len() == 1 {
                    format!("a {}", shown(given, 0))
                } else {
                    format!("a {} and a {}", shown(given, 0), shown(given, 1))
                };

                ("type-mismatch", format!("Rust has no `{op}` for {values}"), None)
            } else {
                let i = given.iter().position(|t| self.is_open(t)).unwrap_or(0);
                let mut types: Vec<String> = fits.iter().map(|f| shown(&f.takes, i)).collect();
                types.sort();
                (
                    "annotation-needed",
                    format!("the type of one side of this `{op}` isn't known"),
                    Some(format!("it can be {}: annotate the binding it comes from", few(&types))),
                )
            };

            self.error(code, span, message).help = help;

            for t in given {
                self.expect(&Ty::Error, t, span);
            }

            return Ty::Error;
        }

        let Operator { takes, ret, waits } = fits.swap_remove(exact);
        self.deferred.extend(waits);

        for (a, b) in takes.iter().zip(given) {
            self.expect(a, b, span);
        }

        ret
    }

    /// Which version of a method does this type have, and what is its type? `of`
    /// is `None` if nothing says what is in the brackets of the type.
    pub(super) fn rust_version(&mut self, name: &str, of: Option<&Ty>, tn: &str, span: &Span) -> Option<(NodeId, Ty)> {
        let ms = self.methods.get(tn)?.iter().filter(|(m, _)| is_version_of(m, name));
        let ids: Vec<NodeId> = ms.map(|m| m.1).collect();

        if let ([one], None) = (&ids[..], of) {
            return Some((*one, self.node_scheme_ty(*one, span)));
        }

        if of.is_some_and(|t| self.has_open(t)) {
            self.solve(false);
        }

        let mut fits: Vec<(NodeId, Ty, Ty)> = Vec::new();
        let mut waits = Vec::new();

        for id in ids {
            let before = self.deferred.len();
            let (is_for, t) = self.with_self(id, span);
            let waiting = self.deferred.split_off(before);

            if of.is_none_or(|of| self.could_be(&is_for, of)) {
                fits.push((id, is_for, t));
                waits.push(waiting);
            }
        }

        // Rust keeps a method for every matrix away from those that have their own
        // with a bound, so the one that says most about the type is meant.
        let sure = |f: &(NodeId, Ty, Ty)| of.is_some_and(|of| self.is_kind_of(of, &f.1));
        let open = |f: &(NodeId, Ty, Ty)| {
            let mut open = Vec::new();
            self.free_vars(&f.1, &mut open);
            open.len()
        };
        let best = (0..fits.len()).filter(|&i| sure(&fits[i])).min_by_key(|&i| open(&fits[i])).unwrap_or(0);
        let rivals = fits.iter().filter(|f| !self.could_be(&f.1, &fits[best].1)).count();

        if rivals > 0 {
            let (kinds, first) = (self.kinds_with(tn, name), &self.impl_of(fits[best].0).ty);
            let mut letters = Vec::new();
            collect_letters(first, &mut |l| letters.push(l.to_string()));
            let letters = if letters.is_empty() { String::new() } else { format!("<{}>", letters.join(", ")) };

            let help = match of {
                Some(_) => "annotate the binding the value comes from".into(),
                None => format!(
                    "give the one you mean a name, as in `type One{letters} = {}`, and call `One.{name}`",
                    crate::print::ty(first)
                ),
            };

            let message = format!("which `{name}` this is isn't known: {kinds} have their own");
            self.error("annotation-needed", span, message).help = Some(help);
        }

        if fits.is_empty() {
            return None;
        }

        let (id, is_for, t) = fits.swap_remove(best);
        self.deferred.append(&mut waits[best]);

        if let Some(of) = of {
            self.expect(&is_for, of, span);
        }

        Some((id, t))
    }

    /// Is `t` of this kind, whatever is still open in it?
    fn is_kind_of(&self, t: &Ty, kind: &Ty) -> bool {
        match (self.resolve(t), self.resolve(kind)) {
            (_, Ty::Var(_)) => true,
            (Ty::Con(n, xs), Ty::Con(m, ys)) => {
                n == m && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| self.is_kind_of(x, y))
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| self.is_kind_of(x, y))
            }
            (t, kind) => t == kind,
        }
    }

    /// The same for a call in the program, which the backend has to know about.
    pub(super) fn rust_method(&mut self, name: &str, of: Option<&Ty>, tn: &str, span: &Span) -> Option<(NodeId, Ty)> {
        let found = self.rust_version(name, of, tn, span)?;
        let version = &self.node_def(found.0).name;

        if version != name {
            self.versions.insert(span.clone(), version.clone());
        }

        Some(found)
    }

    fn impl_of(&self, id: NodeId) -> &'a ImplDef {
        let NodeId::Method(i) = id else { unreachable!("it is a method") };
        self.method_impls[i]
    }
    /// The kinds of a Rust type that have this method.
    pub(super) fn kinds_with(&self, tn: &str, name: &str) -> String {
        let ms = self.methods.get(tn).into_iter().flatten().filter(|(m, _)| is_version_of(m, name));
        let kinds: Vec<String> = ms.map(|m| format!("`{}`", crate::print::ty(&self.impl_of(m.1).ty))).collect();
        few(&kinds)
    }

    /// The type of a method, and the type it is for.
    fn with_self(&mut self, id: NodeId, span: &Span) -> (Ty, Ty) {
        self.is_scheme = true;
        let is_for = self.node_self_ty(id, span);
        self.is_scheme = false;
        let both = Ty::Tuple(vec![is_for, self.node_ty[&id].ty.clone()]);
        let both = self.generalize(&both);
        let Ty::Tuple(mut both) = self.instantiate(&both, span) else { unreachable!() };
        let t = both.pop().expect("there are two");
        (both.pop().expect("there are two"), t)
    }

    pub(super) fn holds_error(&self, t: &Ty) -> bool {
        match self.resolve(t) {
            Ty::Error => true,
            Ty::Con(_, ts) | Ty::Tuple(ts) => ts.iter().any(|t| self.holds_error(t)),
            Ty::Fn(ps, r) => ps.iter().any(|p| self.holds_error(&p.ty)) || self.holds_error(&r),
            Ty::Var(_) | Ty::Param(_) => false,
        }
    }
    pub(super) fn has_open(&self, t: &Ty) -> bool {
        let mut open = Vec::new();
        self.free_vars(t, &mut open);
        !open.is_empty()
    }

    pub(super) fn read_families(&mut self, families: &HashMap<String, Vec<Family>>) {
        self.is_scheme = true;

        for (name, all) in families {
            let read = |f: &Family, c: &mut Self| {
                let params = f.params.iter().zip(0..).map(|(p, i)| (p.clone(), Ty::Param(i))).collect();
                let args = f.args.iter().map(|t| c.conv_type(t, &params, &Span::default())).collect();
                (args, c.conv_type(&f.is, &params, &Span::default()))
            };
            let all = all.iter().map(|f| read(f, self)).collect();
            self.families.insert(name.clone(), all);
        }

        self.is_scheme = false;
    }

    /// The type with what its associated types are. One that depends on a type
    /// that isn't known yet is worked out later.
    pub(super) fn with_families(&mut self, t: Ty, span: &Span) -> Ty {
        if self.families.is_empty() {
            return t;
        }

        match self.resolve(&t) {
            Ty::Con(name, args) => {
                let args: Vec<Ty> = args.into_iter().map(|a| self.with_families(a, span)).collect();

                if !is_family(&name) {
                    return Ty::Con(name, args);
                }

                self.family(&name, &args, span).unwrap_or_else(|| {
                    let is = self.fresh(Kind::Any, span);
                    self.deferred.push(Deferred::Family { name, args, is: is.clone(), span: span.clone() });
                    is
                })
            }
            Ty::Tuple(ts) => Ty::Tuple(ts.into_iter().map(|t| self.with_families(t, span)).collect()),
            Ty::Fn(ps, r) => {
                let ps = ps.into_iter().map(|p| FnParam { ty: self.with_families(p.ty.clone(), span), ..p }).collect();
                Ty::Fn(ps, Box::new(self.with_families(*r, span)))
            }
            t => t,
        }
    }

    /// What an associated type is for these types, if that is known already.
    pub(super) fn family(&mut self, name: &str, args: &[Ty], span: &Span) -> Option<Ty> {
        for (takes, is) in self.families.get(name)? {
            let mut known = HashMap::new();
            let fits = takes.iter().zip(args).map(|(a, b)| self.fits(a, b, &mut known)).collect::<Vec<_>>();

            if fits.contains(&Fits::No) {
                continue;
            }

            if fits.contains(&Fits::Maybe) {
                return None;
            }

            let is = self.subst_params(is, &known);
            return Some(self.with_families(is, span));
        }

        None
    }
    fn fits(&self, wanted: &Ty, t: &Ty, known: &mut HashMap<u32, Ty>) -> Fits {
        let t = self.resolve(t);

        match (wanted, &t) {
            (_, Ty::Error) => Fits::Yes,
            // It follows from the others.
            (Ty::Con(n, _), _) if is_family(n) => Fits::Yes,
            (Ty::Param(p), _) => match known.get(p) {
                Some(k) if self.show(k) == self.show(&t) => Fits::Yes,
                Some(k) if self.could_be(k, &t) => Fits::Maybe,
                Some(_) => Fits::No,
                None => {
                    known.insert(*p, t);
                    Fits::Yes
                }
            },
            (_, Ty::Var(x)) if Self::kind_accepts(self.vars[*x as usize].kind, wanted) => Fits::Maybe,
            (_, Ty::Param(_)) => Fits::Maybe,
            (Ty::Con(n, xs), Ty::Con(m, ys)) if n == m => self.all_fit(xs, ys, known),
            (Ty::Tuple(xs), Ty::Tuple(ys)) => self.all_fit(xs, ys, known),
            _ if *wanted == t => Fits::Yes,
            _ => Fits::No,
        }
    }
    fn all_fit(&self, wanted: &[Ty], ts: &[Ty], known: &mut HashMap<u32, Ty>) -> Fits {
        let fits: Vec<Fits> = wanted.iter().zip(ts).map(|(a, b)| self.fits(a, b, known)).collect();

        if wanted.len() != ts.len() || fits.contains(&Fits::No) {
            Fits::No
        } else if fits.contains(&Fits::Maybe) {
            Fits::Maybe
        } else {
            Fits::Yes
        }
    }

    /// The type that `Deref` leads to.
    pub(super) fn rust_target(&mut self, t: &Ty, span: &Span) -> Option<Ty> {
        let t = self.resolve(t);
        let Ty::Con(n, _) = &t else { return None };
        let n = Some(n).filter(|n| n.starts_with("Rust."))?;
        let Ty::Fn(params, ret) = self.rust_version("deref", Some(&t), n, span)?.1 else { return None };
        self.expect(&params[0].ty, &t, span);
        Some(*ret)
    }
}

/// The name of the type that an impl is for, unless Nozomi has none for it.
fn taken(of: &Having) -> Option<String> {
    let Having::Type(name, parts) = of else { return None };
    let parts = parts.iter().map(taken).collect::<Option<Vec<_>>>()?.join(", ");

    match name.as_str() {
        "Cow" => None,
        tuple if tuple.starts_with('(') => Some(format!("({parts})")),
        _ if parts.is_empty() => Some(name.clone()),
        _ => Some(format!("{name}<{parts}>")),
    }
}

/// Is this a trait of Rust's own library that a function asks for?
fn is_of_std(asked: &str) -> bool {
    asked.strip_prefix(ASKED).is_some_and(|tr| tr.starts_with("Rust.std."))
}

/// Is this a number, a `bool` or a `char`?
fn is_scalar(name: &str) -> bool {
    INTS.contains(&name) || FLOATS.contains(&name) || matches!(name, "bool" | "char")
}

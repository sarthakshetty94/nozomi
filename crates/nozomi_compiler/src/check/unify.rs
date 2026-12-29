//! Type variables: what they stand for so far, and making two types equal.

use super::*;

impl<'a> Checker<'a> {
    pub(super) fn fresh(&mut self, kind: Kind, span: &Span) -> Ty {
        self.vars.push(VarInfo { link: None, kind, fixed_at: None, born_at: span.clone() });
        Ty::Var(self.vars.len() as u32 - 1)
    }

    pub(super) fn resolve(&self, t: &Ty) -> Ty {
        match t {
            Ty::Var(v) => match &self.vars[*v as usize].link {
                Some(l) => self.resolve(l),
                None => t.clone(),
            },
            _ => t.clone(),
        }
    }

    pub(super) fn zonk(&self, t: &Ty) -> Ty {
        match self.resolve(t) {
            Ty::Con(n, args) => Ty::Con(n, args.iter().map(|a| self.zonk(a)).collect()),
            Ty::Fn(ps, r) => Ty::Fn(
                ps.iter().map(|p| FnParam { ty: self.zonk(&p.ty), ..p.clone() }).collect(),
                Box::new(self.zonk(&r)),
            ),
            Ty::Tuple(items) => Ty::Tuple(items.iter().map(|a| self.zonk(a)).collect()),
            other => other,
        }
    }

    pub(super) fn occurs(&self, v: u32, t: &Ty) -> bool {
        match self.resolve(t) {
            Ty::Var(w) => v == w,
            Ty::Con(_, args) => args.iter().any(|a| self.occurs(v, a)),
            Ty::Fn(ps, r) => ps.iter().any(|p| self.occurs(v, &p.ty)) || self.occurs(v, &r),
            Ty::Tuple(items) => items.iter().any(|a| self.occurs(v, a)),
            Ty::Param(_) | Ty::Error => false,
        }
    }

    pub(super) fn kind_accepts(kind: Kind, t: &Ty) -> bool {
        match (kind, t) {
            (Kind::Any, _) | (_, Ty::Error) => true,
            (Kind::Int, Ty::Con(n, _)) => INTS.contains(&n.as_str()),
            (Kind::Float, Ty::Con(n, _)) => FLOATS.contains(&n.as_str()),
            (Kind::Num, Ty::Con(n, _)) => INTS.contains(&n.as_str()) || FLOATS.contains(&n.as_str()),
            _ => false,
        }
    }

    pub(super) fn join_kinds(a: Kind, b: Kind) -> Option<Kind> {
        use Kind::*;
        Some(match (a, b) {
            (Any, k) | (k, Any) => k,
            (Num, k) | (k, Num) => k,
            (Int, Int) => Int,
            (Float, Float) => Float,
            _ => return None,
        })
    }

    /// What is open in a type that meets an error stays unknown.
    fn give_up(&mut self, t: &Ty) {
        match self.resolve(t) {
            Ty::Var(x) => self.vars[x as usize].link = Some(Ty::Error),
            Ty::Con(_, items) | Ty::Tuple(items) => items.iter().for_each(|t| self.give_up(t)),
            Ty::Fn(params, ret) => {
                params.iter().for_each(|p| self.give_up(&p.ty));
                self.give_up(&ret);
            }
            _ => {}
        }
    }

    /// Unify; on failure return the two clashing types, fully resolved.
    pub(super) fn unify(&mut self, a: &Ty, b: &Ty, at: &Span) -> Result<(), (Ty, Ty)> {
        let a = self.resolve(a);
        let b = self.resolve(b);

        match (&a, &b) {
            (Ty::Var(x), Ty::Error) | (Ty::Error, Ty::Var(x)) => {
                // A value that meets an error is an error: one mistake,
                // one message.
                self.vars[*x as usize].link = Some(Ty::Error);
                Ok(())
            }
            (Ty::Error, t) | (t, Ty::Error) => {
                self.give_up(t);
                Ok(())
            }
            (Ty::Var(x), Ty::Var(y)) if x == y => Ok(()),
            (Ty::Param(a2), Ty::Param(b2)) if a2 == b2 => Ok(()),
            (Ty::Var(x), Ty::Var(y)) => {
                let (kx, ky) = (self.vars[*x as usize].kind, self.vars[*y as usize].kind);
                let Some(k) = Self::join_kinds(kx, ky) else { return Err((self.zonk(&a), self.zonk(&b))) };
                self.vars[*y as usize].kind = k;

                if self.vars[*y as usize].fixed_at.is_none() {
                    self.vars[*y as usize].fixed_at = self.vars[*x as usize].fixed_at.clone();
                }

                self.vars[*x as usize].link = Some(b.clone());
                Ok(())
            }
            (Ty::Var(x), t) | (t, Ty::Var(x)) => {
                let x = *x;

                if self.occurs(x, t) {
                    return Err((self.zonk(&a), self.zonk(&b)));
                }

                if !Self::kind_accepts(self.vars[x as usize].kind, t) {
                    return Err((self.zonk(&a), self.zonk(&b)));
                }

                self.vars[x as usize].link = Some(t.clone());
                self.vars[x as usize].fixed_at = Some(at.clone());
                Ok(())
            }
            (Ty::Con(n, xs), Ty::Con(m, ys)) => {
                if n != m || xs.len() != ys.len() {
                    return Err((self.zonk(&a), self.zonk(&b)));
                }

                for (x, y) in xs.clone().iter().zip(ys.clone().iter()) {
                    if self.unify(x, y, at).is_err() {
                        return Err((self.zonk(&a), self.zonk(&b)));
                    }
                }

                Ok(())
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return Err((self.zonk(&a), self.zonk(&b)));
                }

                for (x, y) in xs.clone().iter().zip(ys.clone().iter()) {
                    if self.unify(x, y, at).is_err() {
                        return Err((self.zonk(&a), self.zonk(&b)));
                    }
                }

                Ok(())
            }
            (Ty::Fn(px, rx), Ty::Fn(py, ry)) => {
                if px.len() != py.len() {
                    return Err((self.zonk(&a), self.zonk(&b)));
                }

                // Only a function that is called by its name has labels, so a
                // value can't stand where a call names one.
                for (x, y) in px.clone().iter().zip(py.clone().iter()) {
                    if x.label != y.label || self.unify(&x.ty, &y.ty, at).is_err() {
                        return Err((self.zonk(&a), self.zonk(&b)));
                    }
                }

                let (rx, ry) = (rx.clone(), ry.clone());
                self.unify(&rx, &ry, at).map_err(|_| (self.zonk(&a), self.zonk(&b)))
            }
            _ => Err((self.zonk(&a), self.zonk(&b))),
        }
    }

    /// Unify `found` (the type of the code at `span`) with `expected`,
    /// reporting a `type-mismatch` that names the line that fixed the
    /// expected type.
    pub(super) fn expect(&mut self, expected: &Ty, found: &Ty, span: &Span) {
        let origin = match expected {
            Ty::Var(v) => self.var_origin(*v),
            _ => None,
        };

        if let Err((e, f)) = self.unify(expected, found, span) {
            let (es, fs) = (self.show(&e), self.show(&f));

            if let Some(amount) = self.shifts.get(&(span.start, span.end)).cloned() {
                if is_int(&e) && is_int(&f) {
                    return self.wrong_amount(&es, &fs, &amount);
                }
            }

            let (inside_e, inside_f) = (self.wraps(&e), self.wraps(&f));
            let has_items = self.has_items(&f);
            let wrapper = self.wrapper(&e, &f);
            let missing = match &f {
                Ty::Fn(params, ret) if self.could_be(ret, &e) => params.iter().map(|p| self.show(&p.ty)).collect(),
                _ => Vec::new(),
            };
            let is_awaited_late = matches!(&f, Ty::Con(n, args) if n == ASYNC && self.could_be(&args[0], &e));
            let err = self.error("type-mismatch", span, format!("expected `{es}`, found `{fs}`"));
            err.label = Some(format!("this is a `{fs}`"));

            if has_labels(&e) && !has_labels(&f) {
                err.help = Some("a function value has no labels: call it without `~`".into());
            } else if has_labels(&f) && !has_labels(&e) {
                err.help = Some("only a call by its name has labels: pass a closure that calls it".into());
            } else if is_dyn(&es) && !is_dyn(&fs) {
                err.help = Some("make one with `dyn &…`".into());
            } else if inside_e.is_some_and(|t| t == f || fs.starts_with('{')) {
                err.help = Some(format!("make one with `{es}.from`"));
            } else if inside_f.is_some_and(|t| t == e) {
                err.help = Some(format!("the `{es}` in it is `.value`"));
            } else if es.starts_with("Vector<") && has_items {
                err.help = Some("`.collect` makes a Vector of its items".into());
            } else if is_awaited_late {
                err.help = Some("`await` it first".into());
            } else if let [argument] = missing.as_slice() {
                err.help = Some(format!("it needs an argument, a `{argument}`"));
            } else if let Some(wrapper) = wrapper {
                err.help = Some(format!("make one with `{wrapper} (…)`"));
            } else if (es.as_str(), fs.as_str()) == ("u8", "char") {
                let help = "`char.from b` makes a character of a byte `b`, and `u8.try_from c` a byte of a \
                            character `c`, as a Result";
                err.help = Some(help.into());
            } else if (es.as_str(), fs.as_str()) == ("char", "u8") {
                err.help = Some("`char.from b` makes a character of a byte `b`".into());
            }

            if let Some(o) = origin {
                if o != *span {
                    err.notes.push((o, format!("this makes it a `{es}`")));
                }
            }
        }
    }

    /// The amount of a shift has the type of its value.
    fn wrong_amount(&mut self, expected: &str, found: &str, amount: &Span) {
        let e = self.error("type-mismatch", amount, format!("expected `{expected}`, found `{found}`"));
        e.label = Some(format!("this is a `{found}`"));
        let rule = "both sides of a shift have the same type";

        if always_fits(found, expected) {
            e.help = Some(format!("{rule}: write `{expected}.from` before the amount"));
            e.fix = Fix::replace(Applies::Machine, amount.clone(), format!("{expected}.from "));
        } else {
            e.help = Some(format!(
                "{rule}: `{expected}.truncate_from …` cuts off a larger number, and `{expected}.try_from …` gives a Result"
            ));
        }
    }

    /// What makes an `expected` of a `found`: `Ok` or `Some`.
    pub(super) fn wrapper(&self, expected: &Ty, found: &Ty) -> Option<&'static str> {
        let Ty::Con(name, args) = self.resolve(expected) else { return None };

        let wrapper = match name.as_str() {
            "Result" => "Ok",
            "Option" => "Some",
            _ => return None,
        };

        self.could_be(&args[0], found).then_some(wrapper)
    }

    /// The type in a `distinct` type.
    pub(super) fn wraps(&self, t: &Ty) -> Option<Ty> {
        let Ty::Con(name, _) = self.resolve(t) else { return None };
        let info = self.structs.get(&name).filter(|s| s.is_distinct)?;

        match info.fields[0].1 {
            Type::Path { segments, args } if args.is_empty() => Some(Ty::Con(segments.join("."), vec![])),
            _ => None,
        }
    }

    pub(super) fn var_origin(&self, v: u32) -> Option<Span> {
        let mut v = v;

        loop {
            let info = &self.vars[v as usize];

            if let Some(s) = &info.fixed_at {
                return Some(s.clone());
            }

            match &info.link {
                Some(Ty::Var(w)) => v = *w,
                _ => return None,
            }
        }
    }

    /// Whether `t` is of that kind; if not, it has told so.
    pub(super) fn require_kind(&mut self, t: &Ty, kind: Kind, span: &Span, what: &str) -> bool {
        let fits = match self.resolve(t) {
            Ty::Var(v) => match Self::join_kinds(self.vars[v as usize].kind, kind) {
                Some(k) => {
                    self.vars[v as usize].kind = k;
                    true
                }
                None => false,
            },
            r => Self::kind_accepts(kind, &r),
        };

        if !fits {
            let s = self.show(t);
            self.error("type-mismatch", span, format!("{what} needs {}, found `{s}`", kind_name(kind)));
        }

        fits
    }

    pub fn show(&self, t: &Ty) -> String {
        match self.resolve(t) {
            Ty::Var(v) => match self.vars[v as usize].kind {
                Kind::Int => "{integer}".into(),
                Kind::Float => "{float}".into(),
                Kind::Num => "{number}".into(),
                Kind::Any => "_".into(),
            },
            Ty::Con(n, args) if n == "Option" && args.len() == 1 => match self.resolve(&args[0]) {
                Ty::Fn(..) => format!("({})?", self.show(&args[0])),
                Ty::Con(name, _) if name == ASYNC => format!("({})?", self.show(&args[0])),
                _ => format!("{}?", self.show(&args[0])),
            },
            Ty::Con(n, args) if n == ASYNC => format!("async {}", self.show(&args[0])),
            Ty::Con(n, args) if n == "MutPtr" || n == "ConstPtr" => {
                let kind = if n == "MutPtr" { "mut" } else { "const" };
                format!("*{kind} {}", crate::print::behind_borrow(self.show(&args[0])))
            }
            Ty::Con(n, args) if args.is_empty() => written_name(&n).to_string(),
            Ty::Con(n, args) => {
                format!("{}<{}>", written_name(&n), args.iter().map(|a| self.show(a)).collect::<Vec<_>>().join(", "))
            }
            Ty::Tuple(items) if items.is_empty() => "()".into(),
            Ty::Tuple(items) => format!("({})", items.iter().map(|a| self.show(a)).collect::<Vec<_>>().join(", ")),
            Ty::Fn(ps, r) => {
                let mut parts: Vec<String> = ps
                    .iter()
                    .map(|p| {
                        let s = match self.resolve(&p.ty) {
                            Ty::Fn(..) => format!("({})", self.show(&p.ty)),
                            _ => self.show(&p.ty),
                        };

                        match &p.label {
                            Some(l) => format!("~{l}:{s}"),
                            None => s,
                        }
                    })
                    .collect();
                if parts.is_empty() {
                    parts.push("()".into());
                }

                parts.push(match self.resolve(&r) {
                    Ty::Fn(..) => format!("({})", self.show(&r)),
                    _ => self.show(&r),
                });
                parts.join(" -> ")
            }
            Ty::Param(p) => self.params[p as usize].name.clone(),
            Ty::Error => "{error}".into(),
        }
    }

    pub(super) fn instantiate(&mut self, s: &Scheme, span: &Span) -> Ty {
        if s.vars.is_empty() && s.params.is_empty() {
            return self.with_families(s.ty.clone(), span);
        }

        let mut map = HashMap::new();

        for v in &s.vars {
            let kind = self.vars[*v as usize].kind;
            map.insert(*v, self.fresh(kind, span));
        }

        let mut pmap = HashMap::new();

        for p in &s.params {
            let t = self.fresh(Kind::Any, span);

            for b in self.params[*p as usize].bounds.clone() {
                self.deferred.push(Deferred::Impl { ty: t.clone(), tr: b, span: span.clone(), param: Some(*p) });
            }

            pmap.insert(*p, t);
        }

        for p in &s.params {
            for (name, item) in self.params[*p as usize].items.clone() {
                let result = match item {
                    // `T.Item`, which the function's type doesn't mention.
                    Ty::Param(q) if self.params[q as usize].of.is_some() && !pmap.contains_key(&q) => continue,
                    item => self.subst_params(&item, &pmap),
                };

                self.deferred.push(Deferred::Item { of: pmap[p].clone(), name, result, span: span.clone() });
            }
        }

        let t = self.subst_vars(&s.ty, &map);
        let t = self.subst_params(&t, &pmap);
        self.with_families(t, span)
    }

    pub(super) fn subst_params(&self, t: &Ty, map: &HashMap<u32, Ty>) -> Ty {
        match self.resolve(t) {
            Ty::Param(p) => map.get(&p).cloned().unwrap_or(Ty::Param(p)),
            Ty::Con(n, args) => Ty::Con(n, args.iter().map(|a| self.subst_params(a, map)).collect()),
            Ty::Fn(ps, r) => Ty::Fn(
                ps.iter().map(|p| FnParam { ty: self.subst_params(&p.ty, map), ..p.clone() }).collect(),
                Box::new(self.subst_params(&r, map)),
            ),
            Ty::Tuple(items) => Ty::Tuple(items.iter().map(|a| self.subst_params(a, map)).collect()),
            other => other,
        }
    }

    pub(super) fn free_params(&self, t: &Ty, out: &mut Vec<u32>) {
        match self.resolve(t) {
            Ty::Param(p) => {
                if !out.contains(&p) {
                    out.push(p)
                }
            }
            Ty::Con(_, args) => args.iter().for_each(|a| self.free_params(a, out)),
            Ty::Fn(ps, r) => {
                ps.iter().for_each(|p| self.free_params(&p.ty, out));
                self.free_params(&r, out);
            }
            Ty::Tuple(items) => items.iter().for_each(|a| self.free_params(a, out)),
            _ => {}
        }
    }

    pub(super) fn new_param(&mut self, name: &str, bounds: Vec<String>) -> Ty {
        self.params.push(ParamInfo { name: name.to_string(), bounds, items: Vec::new(), of: None });
        Ty::Param(self.params.len() as u32 - 1)
    }

    /// `<T: Container<Item = u32>, U>`: a parameter for each name.
    pub(super) fn new_params(&mut self, bounds: &[Bound], names: &mut HashMap<String, Ty>, span: &Span) {
        for b in bounds {
            for (name, place) in b.traits.iter().zip(&b.places) {
                // `link` has looked for the trait of a Rust crate.
                if !name.starts_with("Rust.") {
                    self.is_known_trait(name, place, true);
                }
            }

            let p = self.new_param(&b.param, b.traits.clone());
            names.insert(b.param.clone(), p);
        }

        for b in bounds {
            let Ty::Param(p) = names[&b.param] else { continue };

            for (name, ty) in &b.items {
                let ty = self.conv_type(ty, names, span);
                let is_there = name.starts_with(ASKED) || self.trait_item(&b.traits, name).is_some();

                if !is_there {
                    self.no_item(&Ty::Param(p), name, span);
                }

                self.params[p as usize].items.push((name.clone(), ty));
            }
        }
    }

    /// The `type Item` line of one of these traits.
    fn trait_item(&self, traits: &[String], name: &str) -> Option<&'a TypeItem> {
        let traits = self.with_supers(traits);
        let mut items = traits.iter().filter_map(|t| self.traits.get(t)).flat_map(|t| &t.types);
        items.find(|i| i.name == name).copied()
    }

    /// `T.Item`, with `t` as `T`.
    pub(super) fn item_of(&mut self, t: &Ty, name: &str, span: &Span) -> Ty {
        let t = self.resolve(t);

        match &t {
            Ty::Error => return Ty::Error,
            Ty::Var(_) => {
                let result = self.fresh(Kind::Any, span);
                self.deferred.push(Deferred::Item {
                    of: t,
                    name: name.into(),
                    result: result.clone(),
                    span: span.clone(),
                });
                return result;
            }
            Ty::Param(p) => {
                let info = &self.params[*p as usize];

                if let Some((_, item)) = info.items.iter().find(|i| i.0 == name) {
                    return item.clone();
                }

                let full = format!("{}.{name}", info.name);

                if let Some(item) = self.trait_item(&info.bounds, name) {
                    let made = self.new_param(&full, item.bounds.clone());
                    self.params.last_mut().expect("made just now").of = Some((*p, name.into()));
                    self.params[*p as usize].items.push((name.into(), made.clone()));
                    return made;
                }
            }
            Ty::Con(n, args) => {
                let of = self.impls.get(n).cloned().unwrap_or_default();

                if let Some((imp, ty)) = self.items.get(&(n.clone(), name.to_string())).copied() {
                    let names = impl_args(imp).zip(args.iter().cloned()).collect();
                    self.self_ty.push(t.clone());
                    let item = self.conv_type(ty, &names, span);
                    self.self_ty.pop();
                    return item;
                }

                // `check_items` says that it is missing.
                if self.trait_item(&of, name).is_some() {
                    return Ty::Error;
                }
            }
            _ => {}
        }

        self.no_item(&t, name, span);
        Ty::Error
    }

    fn no_item(&mut self, t: &Ty, name: &str, span: &Span) {
        let message = format!("`{}` has no type `{name}`", self.show(t));

        // It may be missing because the trait is.
        if self.errors.iter().any(|e| e.message == message || e.span == *span && e.code == "missing-impl") {
            return;
        }

        let owners = self.traits.iter().filter(|t| t.1.types.iter().any(|i| i.name == name));
        let owner = owners.map(|t| t.0.clone()).min_by_key(|t| (STD_TRAITS.contains(&t.as_str()), t.clone()));
        let help = owner.map(|tr| match t {
            Ty::Param(_) => format!("the trait `{tr}` has one: `{}: {tr}`", self.show(t)),
            _ => format!("write `type {name} = …` in `impl {tr} for {}`", self.show(t)),
        });
        self.error("unknown-type", span, message).help = help;
    }

    pub(super) fn subst_vars(&self, t: &Ty, map: &HashMap<u32, Ty>) -> Ty {
        match self.resolve(t) {
            Ty::Var(v) => map.get(&v).cloned().unwrap_or(Ty::Var(v)),
            Ty::Con(n, args) => Ty::Con(n, args.iter().map(|a| self.subst_vars(a, map)).collect()),
            Ty::Fn(ps, r) => Ty::Fn(
                ps.iter().map(|p| FnParam { ty: self.subst_vars(&p.ty, map), ..p.clone() }).collect(),
                Box::new(self.subst_vars(&r, map)),
            ),
            Ty::Tuple(items) => Ty::Tuple(items.iter().map(|a| self.subst_vars(a, map)).collect()),
            other => other,
        }
    }

    pub(super) fn free_vars(&self, t: &Ty, out: &mut Vec<u32>) {
        match self.resolve(t) {
            Ty::Var(v) => {
                if !out.contains(&v) {
                    out.push(v)
                }
            }
            Ty::Con(_, args) => args.iter().for_each(|a| self.free_vars(a, out)),
            Ty::Fn(ps, r) => {
                ps.iter().for_each(|p| self.free_vars(&p.ty, out));
                self.free_vars(&r, out);
            }
            Ty::Tuple(items) => items.iter().for_each(|a| self.free_vars(a, out)),
            Ty::Param(_) | Ty::Error => {}
        }
    }

    /// Generalise what the body left open: plain type variables
    /// become type parameters. Number types and values still waiting on a
    /// method call stay open, for the module's call sites to fix.
    pub(super) fn generalize(&self, t: &Ty) -> Scheme {
        let mut fv = Vec::new();
        self.free_vars(t, &mut fv);
        let mut locked = Vec::new();

        for d in &self.deferred {
            match d {
                Deferred::Member { recv, result, .. } => {
                    self.free_vars(recv, &mut locked);
                    self.free_vars(result, &mut locked);
                }
                Deferred::Index { base, idx, result, .. } => {
                    self.free_vars(base, &mut locked);
                    self.free_vars(idx, &mut locked);
                    self.free_vars(result, &mut locked);
                }
                Deferred::Iter { coll, elem, .. } | Deferred::Items { given: coll, elem, .. } => {
                    self.free_vars(coll, &mut locked);
                    self.free_vars(elem, &mut locked);
                }
                Deferred::Dyn { value, result, .. } => {
                    self.free_vars(value, &mut locked);
                    self.free_vars(result, &mut locked);
                }
                Deferred::Family { args, is, .. } => {
                    args.iter().for_each(|t| self.free_vars(t, &mut locked));
                    self.free_vars(is, &mut locked);
                }
                // A function without annotations stays open to every type.
                Deferred::Impl { tr: name, .. } | Deferred::Item { name, .. } if name.starts_with(ASKED) => {}
                Deferred::Item { of, result, .. } => {
                    self.free_vars(of, &mut locked);
                    self.free_vars(result, &mut locked);
                }
                Deferred::Convert { from, to, .. } => {
                    self.free_vars(from, &mut locked);
                    self.free_vars(to, &mut locked);
                }
                Deferred::Spawn { child: a, error: b, .. } | Deferred::Scope { result: a, error: b, .. } => {
                    self.free_vars(a, &mut locked);
                    self.free_vars(b, &mut locked);
                }
                Deferred::Impl { ty, .. } | Deferred::Logic { sides: ty, .. } => self.free_vars(ty, &mut locked),
                Deferred::Variant { ty, payload, .. } => {
                    self.free_vars(ty, &mut locked);
                    payload.iter().for_each(|t| self.free_vars(t, &mut locked));
                }
                Deferred::RecordVariant { ty, fields, .. } => {
                    self.free_vars(ty, &mut locked);
                    fields.iter().for_each(|(_, t, _)| self.free_vars(t, &mut locked));
                }
            }
        }

        let vars = fv.into_iter().filter(|v| self.vars[*v as usize].kind == Kind::Any && !locked.contains(v)).collect();
        let mut params = Vec::new();
        self.free_params(t, &mut params);
        Scheme { vars, params, ty: t.clone() }
    }
}

/// The names an `impl` gives the arguments of its type: `T` in
/// `impl Container for Stack<T>`.
pub(crate) fn impl_args(imp: &ImplDef) -> impl Iterator<Item = String> + '_ {
    let args: &[Type] = if let Type::Path { args, .. } = &imp.ty { args } else { &[] };
    args.iter().map(|a| crate::eval::type_last_name(a).unwrap_or_default())
}

/// Is this a function type that names a label?
fn has_labels(t: &Ty) -> bool {
    matches!(t, Ty::Fn(params, _) if params.iter().any(|p| p.label.is_some()))
}

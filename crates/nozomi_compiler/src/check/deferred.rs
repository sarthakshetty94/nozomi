//! Questions that wait until more types are known.

use super::*;

impl<'a> Checker<'a> {
    pub(super) fn solve(&mut self, final_pass: bool) {
        loop {
            let mut progress = false;
            let pending = std::mem::take(&mut self.deferred);

            for d in pending {
                match self.try_deferred(d) {
                    None => progress = true,
                    Some(d) => self.deferred.push(d),
                }
            }

            if !progress {
                break;
            }
        }

        if !final_pass {
            return;
        }

        self.settle_logic();

        if self.is_eval {
            self.numbers_are_i64();
        }

        // A number with a point is an `f64`, if nothing says otherwise.
        let floats: Vec<(Ty, Span)> = self
            .deferred
            .iter()
            .filter_map(|d| match d {
                Deferred::Member { recv, span, .. } | Deferred::Impl { ty: recv, span, .. } => match self.resolve(recv)
                {
                    Ty::Var(v) if self.vars[v as usize].kind == Kind::Float => Some((recv.clone(), span.clone())),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let mut open = Vec::new();

        for d in &self.deferred {
            if let Deferred::Family { args, span, .. } = d {
                let mut inside = Vec::new();
                args.iter().for_each(|t| self.free_vars(t, &mut inside));
                let floats = inside.into_iter().filter(|v| self.vars[*v as usize].kind == Kind::Float);
                open.extend(floats.map(|v| (Ty::Var(v), span.clone())));
            }
        }

        for (t, span) in floats.into_iter().chain(open) {
            self.expect(&con("f64"), &t, &span);
        }

        self.solve(false);
        // Converts with an open target: the function's error type is the
        // error it passes on.
        let pending = std::mem::take(&mut self.deferred);
        let mut rest = Vec::new();

        for d in pending {
            if let Deferred::Convert { from, to, span } = &d {
                if matches!(self.resolve(to), Ty::Var(_)) {
                    let (f, t, s) = (from.clone(), to.clone(), span.clone());
                    self.expect(&t, &f, &s);
                    continue;
                }
            }

            rest.push(d);
        }

        self.deferred = rest;
        self.solve(false);

        for d in std::mem::take(&mut self.deferred) {
            match d {
                Deferred::Member { name, span, .. } => {
                    let e = self.error(
                        "annotation-needed",
                        &span,
                        format!("the type of this value isn't known here, so `.{name}` can't be looked up"),
                    );
                    e.label = Some("a method call or a field needs the receiver's type".into());
                    e.help = Some("annotate the binding or parameter this value comes from".into());
                }
                Deferred::Dyn { result, span, .. } => {
                    if matches!(self.resolve(&result), Ty::Var(_)) {
                        let e = self.error("annotation-needed", &span, "which trait is this a `dyn` of?");
                        e.help = Some("say it, as in `let shape: &dyn Shape = dyn &circle`".into());
                    }
                }
                Deferred::Index { span, .. } => {
                    self.error(
                        "annotation-needed",
                        &span,
                        "the type of this value isn't known here, so it can't be indexed",
                    );
                }
                Deferred::Iter { span, .. } => {
                    self.error(
                        "annotation-needed",
                        &span,
                        "the type of this value isn't known here, so it can't be looped over",
                    );
                }
                Deferred::Convert { from, to, span } => {
                    let (f, t) = (self.show(&from), self.show(&to));
                    self.error("type-mismatch", &span, format!("`try` can't turn a `{f}` error into `{t}`"));
                }
                // Still unknown: this reports it.
                Deferred::Variant { name, ty, span, .. } | Deferred::RecordVariant { name, ty, span, .. } => {
                    drop(self.variant_payload(&name, &ty, &span))
                }
                Deferred::Spawn { child, span, .. } => self.expect(&unit(), &child, &span),
                // Still unknown: another error already covers the type.
                Deferred::Family { name, args, span, .. } => {
                    // One for all types that this value leaves open.
                    let is_told = self.errors.iter().any(|e| e.span.start == span.start);

                    if is_told || args.iter().any(|t| self.holds_error(t)) {
                        continue;
                    }

                    let name = name.rsplit('.').next().unwrap_or_default();

                    if args.iter().any(|t| self.has_open(t)) {
                        let message =
                            format!("the type of this isn't known: Rust's `{name}` depends on what is open in it");
                        self.error("annotation-needed", &span, message).help =
                            Some("annotate the binding or parameter this value comes from".into());
                    } else {
                        let of = args.iter().map(|t| format!("`{}`", self.show(t))).collect::<Vec<_>>().join(", ");
                        self.error("missing-impl", &span, format!("Rust has no `{name}` for {of}"));
                    }
                }
                Deferred::Impl { .. }
                | Deferred::Item { .. }
                | Deferred::Items { .. }
                | Deferred::Logic { .. }
                | Deferred::Scope { .. } => {}
            }
        }
    }

    /// `f` is `xs.zip` or `xs.extend`, and `at` is where it gets its items.
    pub(super) fn items_given(&mut self, f: &Span, at: &Span) {
        for d in &mut self.deferred {
            if let Deferred::Items { span, .. } = d {
                if span == f {
                    *span = at.clone();
                }
            }
        }

        self.settle_items(false);
    }

    /// Settle what `xs.zip` and `xs.extend` take. At the end of a function
    /// that doesn't say it, that is a Vector.
    pub(super) fn settle_items(&mut self, is_end: bool) {
        for d in std::mem::take(&mut self.deferred) {
            let is_items = matches!(d, Deferred::Items { .. });

            match if is_items { self.try_deferred(d) } else { Some(d) } {
                Some(Deferred::Items { given, elem, span }) if is_end => {
                    self.expect(&Ty::Con("Vector".into(), vec![elem]), &given, &span);
                }
                left => self.deferred.extend(left),
            }
        }
    }

    /// Makes an `i64` of each whole number that nothing says the type of. One with a method
    /// comes first: in `3.pow 4`, that tells what the 4 is.
    fn numbers_are_i64(&mut self) {
        let receiver = |d: &Deferred| if let Deferred::Member { recv, .. } = d { Some(recv.clone()) } else { None };

        while let Some(t) = self.deferred.iter().filter_map(receiver).find(|t| self.is_open_number(t)) {
            self.expect(&con("i64"), &t, &NOWHERE);
            self.solve(false);
        }

        for v in 0..self.vars.len() as u32 {
            if self.is_open_number(&Ty::Var(v)) {
                self.expect(&con("i64"), &Ty::Var(v), &NOWHERE);
            }
        }

        self.solve(false);
    }

    fn is_open_number(&self, t: &Ty) -> bool {
        matches!(self.resolve(t), Ty::Var(v) if matches!(self.vars[v as usize].kind, Kind::Int | Kind::Num))
    }

    /// An `&&` or `||` between values that nothing says the type of is one
    /// between `bool`s.
    pub(super) fn settle_logic(&mut self) {
        let (logic, others) =
            std::mem::take(&mut self.deferred).into_iter().partition(|d| matches!(d, Deferred::Logic { .. }));
        self.deferred = others;

        for d in logic {
            if let Some(Deferred::Logic { sides, span }) = self.try_deferred(d) {
                self.expect(&con("bool"), &sides, &span);
            }
        }

        self.solve(false);
    }

    /// The numbers in a list or a tuple that nothing else says the type of are `only`.
    fn numbers_inside(&mut self, t: &Ty, only: &Ty, span: &Span) {
        let (Ty::Tuple(parts) | Ty::Con(_, parts)) = t else { return };

        for part in parts {
            match self.resolve(part) {
                Ty::Var(v) if self.vars[v as usize].kind != Kind::Any => self.expect(only, part, span),
                part => self.numbers_inside(&part, only, span),
            }
        }
    }

    /// Try to settle one deferred constraint; give it back if its type is
    /// still unknown.
    pub(super) fn try_deferred(&mut self, d: Deferred) -> Option<Deferred> {
        match d {
            Deferred::Variant { name, ty, payload, span } => {
                if matches!(self.resolve(&ty), Ty::Var(_)) {
                    return Some(Deferred::Variant { name, ty, payload, span });
                }

                if let Some((found, _)) = self.variant_payload(&name, &ty, &span) {
                    if found.len() == payload.len() {
                        for (a, b) in found.iter().zip(&payload) {
                            self.expect(a, b, &span);
                        }
                    } else {
                        self.error(
                            "type-mismatch",
                            &span,
                            format!("`.{name}` holds {} value(s), but {} were given", found.len(), payload.len()),
                        );
                    }
                }

                None
            }
            Deferred::RecordVariant { name, ty, fields, span } => {
                if matches!(self.resolve(&ty), Ty::Var(_)) {
                    return Some(Deferred::RecordVariant { name, ty, fields, span });
                }

                self.record_variant(&name, &ty, &fields, &span);
                None
            }
            Deferred::Member { recv, name, result, span, trusted } => {
                if matches!(self.resolve(&recv), Ty::Var(_)) {
                    return Some(Deferred::Member { recv, name, result, span, trusted });
                }

                let outer = std::mem::replace(&mut self.trusted, trusted);
                let mut t = self.member(&recv, &name, &span);
                self.trusted = outer;

                if let Ty::Fn(params, _) = self.resolve(&result) {
                    let given: Vec<_> = params.into_iter().map(|p| (p.label, p.ty, span.clone())).collect();
                    t = self.fit_char(&span, t, &given);
                }

                // A call of it was checked without knowing what it takes.
                if let Ty::Fn(params, _) = self.resolve(&t) {
                    let calls = std::mem::take(&mut self.late_calls);
                    let (its, others): (Vec<_>, Vec<_>) = calls.into_iter().partition(|c| c.0 == result);
                    self.late_calls = others;
                    let before = self.errors.len();

                    for (_, args) in its {
                        self.label_order(&params, &args);

                        for (label, _, at) in &args {
                            if label.is_some() && !params.iter().any(|p| p.label == *label) {
                                let label = label.as_deref().unwrap_or_default();
                                self.error("type-mismatch", at, format!("there is no parameter `~{label}`"));
                            }
                        }
                    }

                    // The call didn't have this shape: one mistake, one message.
                    if self.errors.len() > before {
                        t = Ty::Error;
                    }
                }

                self.expect(&result, &t, &span);
                None
            }
            Deferred::Dyn { value, result, span } => {
                let of = match self.resolve(&result) {
                    Ty::Var(_) => return Some(Deferred::Dyn { value, result, span }),
                    Ty::Con(of, _) if is_dyn(&of) => of,
                    Ty::Error => return None,
                    _ => {
                        let message = format!("a `dyn` can't be a `{}`", self.show(&result));
                        self.error("type-mismatch", &span, message).help = Some("remove the `dyn`".into());
                        return None;
                    }
                };

                let tr = of.trim_start_matches(&dyn_type("")).to_string();
                let is_same = matches!(self.resolve(&value), Ty::Con(n, _) if n == of);

                match self.implements(&value, &tr) {
                    None => return Some(Deferred::Dyn { value, result, span }),
                    Some(false) if !is_same => self.impl_error(&value, &tr, &span, None),
                    _ => {}
                }

                None
            }
            Deferred::Spawn { child, error, span } => {
                match self.resolve(&child) {
                    Ty::Var(_) => return Some(Deferred::Spawn { child, error, span }),
                    Ty::Con(n, of) if n == "Result" => {
                        self.expect(&unit(), &of[0], &span);
                        self.expect(&error, &of[1], &span);
                    }
                    t if t == unit() || t == Ty::Error => {}
                    t => {
                        let message = format!("this task gives a `{}` that nothing uses", self.show(&t));
                        self.error("unused-result", &span, message).help =
                            Some("a task gives `()` or a `Result<(), …>`; `join` has the results of several".into());
                    }
                }

                None
            }
            Deferred::Scope { result, error, span } => {
                match self.resolve(&result) {
                    Ty::Var(_) => return Some(Deferred::Scope { result, error, span }),
                    Ty::Con(n, of) if n == "Result" => self.expect(&of[1], &error, &span),
                    _ => self.calm_scopes.push((error, span)),
                }

                None
            }
            Deferred::Family { name, args, is, span } => {
                let Some(found) = self.family(&name, &args, &span) else {
                    return Some(Deferred::Family { name, args, is, span });
                };
                self.expect(&found, &is, &span);
                None
            }
            Deferred::Item { of, name, result, span } if name.starts_with(ASKED) => {
                if self.has_open(&of) || self.has_open(&result) {
                    return Some(Deferred::Item { of, name, result, span });
                }

                self.rust_relation(&of, name.trim_start_matches(ASKED), &result, &span);
                None
            }
            Deferred::Item { of, name, result, span } => match self.resolve(&of) {
                Ty::Var(_) => Some(Deferred::Item { of, name, result, span }),
                of => {
                    let t = self.item_of(&of, &name, &span);

                    if let Err((needed, found)) = self.unify(&result, &t, &span) {
                        let [needed, found, of] = [&needed, &found, &of].map(|t| self.show(t));
                        let message = format!("the `{name}` of `{of}` is `{found}`, but it must be `{needed}` here");
                        self.error("type-mismatch", &span, message);
                    }

                    None
                }
            },
            Deferred::Index { base, idx, result, span } => match self.resolve(&base) {
                Ty::Var(_) => Some(Deferred::Index { base, idx, result, span }),
                b => {
                    let t = self.index_type(&b, &idx, &span);
                    self.expect(&result, &t, &span);
                    None
                }
            },
            Deferred::Iter { coll, elem, span } => match self.resolve(&coll) {
                Ty::Var(_) => Some(Deferred::Iter { coll, elem, span }),
                c => {
                    let t = self.elem_type(&c, &span);
                    self.expect(&elem, &t, &span);
                    None
                }
            },
            Deferred::Logic { sides, span } => {
                match self.resolve(&sides) {
                    Ty::Var(_) => return Some(Deferred::Logic { sides, span }),
                    t if is_int(&t) => {}
                    _ => self.expect(&con("bool"), &sides, &span),
                }

                None
            }
            Deferred::Items { given, elem, span } => {
                let found = self.resolve(&given);

                let elem = match &found {
                    Ty::Var(_) => return Some(Deferred::Items { given, elem, span }),
                    t if self.has_items(t) => (self.elem_type(t, &span), elem),
                    _ => (found, Ty::Con("Vector".into(), vec![elem])),
                };

                self.expect(&elem.1, &elem.0, &span);
                None
            }
            Deferred::Impl { ty, tr, span, param } if self.shapes.is_some_and(|s| s.contains_key(&tr)) => {
                match self.resolve(&ty) {
                    Ty::Var(v) if tr.starts_with("integer ") && self.vars[v as usize].kind != Kind::Any => {
                        let shape = self.shapes.and_then(|s| s.get(&tr)).expect("checked just now");
                        let only = self.conv_type(shape, &HashMap::new(), &span);
                        self.expect(&only, &ty, &span);
                    }
                    Ty::Var(_) => return Some(Deferred::Impl { ty, tr, span, param }),
                    t @ Ty::Fn(..) => {
                        let shape = self.shapes.and_then(|s| s.get(&tr)).expect("checked just now");
                        let shape = self.conv_type(shape, &HashMap::new(), &span);
                        self.expect(&shape, &t, &span);
                    }
                    t if tr.starts_with("integers ") => {
                        let shape = self.shapes.and_then(|s| s.get(&tr)).expect("checked just now");
                        let only = self.conv_type(shape, &HashMap::new(), &span);
                        self.numbers_inside(&t, &only, &span);
                    }
                    _ => {}
                }

                None
            }
            Deferred::Impl { ty, tr, span, param } if tr.starts_with(ASKED) => {
                if self.has_open(&ty) {
                    return Some(Deferred::Impl { ty, tr, span, param });
                }

                if !self.may_have(&ty, &tr, &mut Vec::new()) {
                    self.no_rust_trait(&ty, &tr, &span);
                }

                None
            }
            Deferred::Impl { ty, tr, span, param } => match self.implements(&ty, &tr) {
                None => Some(Deferred::Impl { ty, tr, span, param }),
                Some(true) => None,
                Some(false) => {
                    self.impl_error(&ty, &tr, &span, param);
                    None
                }
            },
            Deferred::Convert { from, to, span } => {
                let (f, t) = (self.resolve(&from), self.resolve(&to));

                if matches!(t, Ty::Var(_)) || matches!(f, Ty::Var(_)) {
                    return Some(Deferred::Convert { from, to, span });
                }

                if self.unify(&t, &f, &span).is_ok() || matches!(&t, Ty::Con(n, _) if n == "Error") {
                    return None;
                }

                if let Ty::Con(en, args) = &t {
                    if let Some(info) = self.enums.get(en) {
                        let params = info.params.clone();
                        let froms: Vec<(String, Type)> = info
                            .variants
                            .iter()
                            .filter(|v| v.from && v.payload.len() == 1)
                            .map(|v| (v.name.clone(), v.payload[0].clone()))
                            .collect();
                        let map: HashMap<String, Ty> = params.into_iter().zip(args.iter().cloned()).collect();

                        for (variant, p) in froms {
                            let pt = self.conv_type(&p, &map, &span);

                            if self.unify(&pt, &f, &span).is_ok() {
                                self.wrapped_errors.insert(span, (en.clone(), variant));
                                return None;
                            }
                        }
                    }
                }

                let (fs, ts) = (self.show(&f), self.show(&t));
                let e = self.error("type-mismatch", &span, format!("`try` can't turn a `{fs}` error into `{ts}`"));
                e.help = Some(format!(
                    "add a variant `| Name {fs} from` to `{ts}`, or name one here: `try … else .Variant`"
                ));
                None
            }
        }
    }
}

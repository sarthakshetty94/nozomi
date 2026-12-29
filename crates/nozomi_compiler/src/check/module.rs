//! A program's definitions: types, traits, impls and functions, in an order
//! where each function's type is known before it is used.

use super::*;
use crate::fix::{Applies, Edit, Fix};
use crate::lanes;
use crate::rust_crates::is_number;

const FLOAT_ORDER: &str = "floats have no `Ord`, because of NaN: use the `_with` functions, \
     such as `xs.sort_with f64.total_cmp` or `xs.max_with f64.total_cmp`";

impl<'a> Checker<'a> {
    pub(super) fn conv_type(&mut self, t: &Type, params: &HashMap<String, Ty>, span: &Span) -> Ty {
        match t {
            Type::Path { segments, args } => {
                let name = segments.join(".");

                if let Some(p) = params.get(&name).or_else(|| self.generics.iter().rev().find_map(|g| g.get(&name))) {
                    return p.clone();
                }

                // `T.Item`
                if let [first, items @ ..] = &segments[..] {
                    let param = params.get(first).or_else(|| self.generics.iter().rev().find_map(|g| g.get(first)));
                    let of = if first == "Self" { self.self_ty.last() } else { param };

                    if let (Some(of), false) = (of.cloned(), items.is_empty()) {
                        return items.iter().fold(of, |t, name| self.item_of(&t, name, span));
                    }
                }

                let args: Vec<Ty> = args.iter().map(|a| self.conv_arg(&name, a, params, span)).collect();

                match name.as_str() {
                    "Self" => self.self_ty.last().cloned().unwrap_or(Ty::Error),
                    "str" | "String" => con("String"),
                    // A box is transparent to the checker: `.Add (.Num 1) …`.
                    "Box" | "Rc" | "Arc" if args.len() == 1 => args[0].clone(),
                    _ => {
                        let n = if let Some(e) = self.enums.get(&name) {
                            e.params.len()
                        } else if let Some(s) = self.structs.get(&name) {
                            s.params.len()
                        } else {
                            if !self.known_type(&name, span) || !self.holds_enough(&name, args.len(), span) {
                                return Ty::Error;
                            }

                            args.len()
                        };

                        let mut args = args;

                        while args.len() < n {
                            args.push(self.fresh(Kind::Any, span));
                        }

                        let t = Ty::Con(name, args);

                        if self.is_scheme {
                            return t;
                        }

                        self.with_families(t, span)
                    }
                }
            }
            Type::Ref { inner, .. } => match &**inner {
                Type::Dyn(name) => con(&dyn_type(name)),
                Type::Option(some) if matches!(**some, Type::Dyn(_)) => {
                    let Type::Dyn(name) = &**some else { unreachable!() };
                    Ty::Con("Option".into(), vec![con(&dyn_type(name))])
                }
                inner => self.conv_type(inner, params, span),
            },
            Type::Dyn(name) => {
                let message = format!("a `dyn {name}` is always borrowed");

                if !self.errors.iter().any(|e| e.message == message && e.span == *span) {
                    self.error("type-mismatch", span, message).help = Some(format!("write `&dyn {name}`"));
                }

                Ty::Error
            }
            Type::Ptr { mutable, inner } => {
                Ty::Con(if *mutable { "MutPtr" } else { "ConstPtr" }.into(), vec![self.conv_type(inner, params, span)])
            }
            Type::Tuple(items) => Ty::Tuple(items.iter().map(|a| self.conv_type(a, params, span)).collect()),
            Type::Array { elem, .. } | Type::Slice(elem) => {
                Ty::Con("Vector".into(), vec![self.conv_type(elem, params, span)])
            }
            Type::Option(inner) => Ty::Con("Option".into(), vec![self.conv_type(inner, params, span)]),
            Type::Fn { params: ps, ret } => {
                let ps: Vec<Ty> = ps.iter().map(|p| self.conv_type(p, params, span)).collect();
                let r = self.conv_type(ret, params, span);
                fn_ty(ps, r)
            }
            Type::Infer => self.fresh(Kind::Any, span),
        }
    }

    /// An argument of the type `of`, which is a number in `Matrix<f64, 3>`.
    fn conv_arg(&mut self, of: &str, arg: &Type, params: &HashMap<String, Ty>, span: &Span) -> Ty {
        match arg {
            Type::Path { segments, .. } if of.starts_with("Rust.") && is_number(&segments[0]) => con(&segments[0]),
            _ => self.conv_type(arg, params, span),
        }
    }

    /// Is there a type called this, that the program doesn't declare?
    fn known_type(&mut self, name: &str, span: &Span) -> bool {
        let known = crate::builtins::is_builtin_type(name)
            || name.contains('.')
            || is_dyn(name)
            || matches!(name, "Error" | "Range" | "MutPtr" | "ConstPtr" | "Ordering" | "Tasks" | ASYNC);
        let message = format!("there is no type `{name}`");

        if !known && !self.errors.iter().any(|e| e.message == message) {
            self.error("unknown-type", span, message).help = elsewhere(name).map(|t| format!("here it is `{t}`"));
        }

        known
    }

    /// Has a built-in type been told what it holds?
    fn holds_enough(&mut self, name: &str, given: usize, span: &Span) -> bool {
        let needed = builtin_arity(name);

        if given >= needed {
            return true;
        }

        let (what, example) = if needed == 1 { ("type", "T") } else { ("types", "K, V") };
        let message = format!("`{name}` needs the {what} of what it holds");

        if !self.errors.iter().any(|e| e.message == message) {
            self.error("type-mismatch", span, message).help = Some(format!("write `{name}<{example}>`"));
        }

        false
    }

    /// Do the types that structs and enums hold exist?
    fn check_fields(&mut self, items: &'a [Stmt]) {
        for item in items {
            // Each type, and the name of the field or variant that has it.
            let (name, deriving, generics, types, attributes, span) = match item {
                Stmt::Struct(s) => {
                    let types: Vec<_> = s.fields.iter().map(|(name, t)| (name.clone(), t)).collect();
                    (&s.name, &s.deriving, &s.generics, types, &s.attributes, &s.span)
                }
                Stmt::Enum(e) => {
                    let types = e.variants.iter().flat_map(|v| match &v.payload {
                        VariantPayload::None => vec![],
                        VariantPayload::Tuple(types) => types.iter().map(|t| (v.name.clone(), t)).collect(),
                        VariantPayload::Record(fields) => {
                            fields.iter().map(|(name, t)| (format!("{}.{name}", v.name), t)).collect()
                        }
                    });
                    (&e.name, &e.deriving, &e.generics, types.collect(), &e.attributes, &e.span)
                }
                _ => continue,
            };

            let (deriving, others): (Vec<&String>, Vec<_>) =
                deriving.iter().partition(|tr| DERIVABLE.contains(&tr.as_str()));
            let is_rust = name.starts_with("Rust.");
            let (from_rust, others): (Vec<&String>, Vec<_>) =
                others.into_iter().partition(|tr| tr.starts_with("Rust.") && tr.matches('.').count() > 1);
            let has_drop = self.has_destructor(name);

            if let Some(tr) = from_rust.first().filter(|_| has_drop) {
                let message = format!("`{name}` can't derive `{tr}`: it has a `drop`, and Rust would take it apart");
                self.error("unsupported", span, message);
            }

            for tr in others.into_iter().filter(|_| !is_rust) {
                let e = self.error("unsupported", span, format!("`{tr}` can't be derived"));
                e.help = Some(format!("a type can derive {}", list(&DERIVABLE)));
            }

            if matches!(item, Stmt::Enum(_)) && deriving.iter().any(|tr| *tr == "Default") {
                let e = self.error("unsupported", span, format!("the enum `{name}` can't derive `Default`"));
                e.help = Some(format!("say which variant it is: `impl Default for {name}` with `let default () = …`"));
            }

            let params = generics.iter().map(|g| (g.clone(), Ty::Error)).collect();

            for (member, t) in types {
                let ty = self.conv_type(t, &params, span);
                let has_attribute = attributes.iter().any(|a| !a.is_doc && a.member == member);

                if !is_rust {
                    self.check_part(name, &deriving, t, &ty, span);

                    for tr in &from_rust {
                        if crate::lower::has_borrow(t) {
                            let message = format!("`{name}` can't derive `{tr}`: it holds a borrow");
                            self.error("missing-impl", span, message).help = Some("let it own what it holds".into());
                        } else {
                            self.check_rust_part(name, tr, &ty, has_attribute, span);
                        }
                    }
                }
            }
        }
    }

    /// Rust can have its own String, Vector and Map, and the types that have the
    /// same derive. With an attribute, a field can need another derive, as
    /// `#[command(subcommand)]` does. Then `rustc` knows better.
    fn check_rust_part(&mut self, name: &str, tr: &str, ty: &Ty, has_attribute: bool, span: &Span) {
        let is_known = match self.resolve(ty) {
            Ty::Error | Ty::Param(_) => true,
            Ty::Tuple(ts) => return ts.iter().for_each(|t| self.check_rust_part(name, tr, t, has_attribute, span)),
            Ty::Con(n, args) => match n.as_str() {
                n if matches!(n, "Vector" | "Map" | "Option" | "Result")
                    || (self.set.as_deref() == Some(n)
                        && matches!(tr, "Rust.serde.Serialize" | "Rust.serde.Deserialize")) =>
                {
                    return args.iter().for_each(|t| self.check_rust_part(name, tr, t, has_attribute, span));
                }
                "String" | "bool" | "char" => true,
                n => {
                    INTS.contains(&n)
                        || FLOATS.contains(&n)
                        || n.starts_with("Rust.")
                        || self
                            .impls
                            .get(n)
                            .is_some_and(|all| all.iter().any(|d| d == tr || has_attribute && d.starts_with("Rust.")))
                }
            },
            _ => false,
        };

        if !is_known {
            let part = self.show(ty);
            let e = self.error("missing-impl", span, format!("`{name}` can't derive `{tr}`, which `{part}` lacks"));
            e.help =
                Some("Rust knows numbers, text, Vector, Map, Set and Option, and types with the same derive".into());
        }
    }

    /// A type can derive a trait only when each of its parts has it.
    fn check_part(&mut self, name: &str, deriving: &[&String], t: &Type, ty: &Ty, span: &Span) {
        match (t, ty) {
            // The default is `None`, whatever is in it.
            (Type::Option(t), Ty::Con(_, args)) => {
                let deriving: Vec<_> = deriving.iter().copied().filter(|tr| *tr != "Default").collect();
                return self.check_part(name, &deriving, t, &args[0], span);
            }
            (Type::Tuple(ts), Ty::Tuple(tys)) => {
                return ts.iter().zip(tys).for_each(|(t, ty)| self.check_part(name, deriving, t, ty, span));
            }
            _ => {}
        }

        let copied = as_copied(t, ty);
        let has = |tr: &str| match tr {
            "Copy" | "Clone" => self.implements(&copied, tr) != Some(false),
            "Default" if matches!(t, Type::Ref { .. } | Type::Ptr { .. }) => false,
            _ => self.implements(ty, tr) != Some(false),
        };
        let missing: Vec<String> = deriving.iter().filter(|tr| !has(tr)).map(|tr| format!("`{tr}`")).collect();

        if !missing.is_empty() {
            let part = if crate::lower::has_borrow(t) { crate::print::ty(t) } else { self.show(ty) };
            let missing = list(&missing);
            self.error("missing-impl", span, format!("`{name}` can't derive {missing}, which `{part}` lacks"));
        }
    }

    /// A built-in signature, with each single capital letter a fresh type
    /// variable: `Vector<T> -> (T -> U) -> Vector<U>`.
    pub(super) fn sig(&mut self, s: &str, span: &Span) -> Ty {
        let t = parse_type(s).unwrap_or_else(|e| panic!("bad built-in signature {s:?}: {e:?}"));
        let mut params = HashMap::new();
        collect_letters(&t, &mut |l| {
            params.entry(l.to_string()).or_insert(());
        });
        let mut map = HashMap::new();

        for l in params.keys() {
            let kind = if l == "N" { Kind::Num } else { Kind::Any };
            map.insert(l.clone(), self.fresh(kind, span));
        }

        self.conv_type(&t, &map, span)
    }

    pub(super) fn check(&mut self, file: &'a File) {
        self.interfaces = &file.interfaces;
        self.library = &file.library;
        self.is_eval = file.is_eval;
        let library_type = |name: &str| {
            file.items.iter().find_map(|item| match item {
                Stmt::Struct(d) if crate::link::short_name(&d.name) == name => {
                    file.library.iter().any(|l| l.contains(&d.span.start)).then(|| d.name.clone())
                }
                _ => None,
            })
        };
        self.sorted_map = library_type("SortedMap");
        self.set = library_type("Set");
        self.refused = Some(&file.refused);
        self.unnamed = Some(&file.unnamed);
        self.aliased = Some(&file.aliased);
        self.shapes = Some(&file.shapes);
        self.rust_traits = Some(&file.rust_traits);
        self.collect_language_traits();
        self.collect(&file.items);
        self.index_names();
        self.check_declared_once(&file.items);
        self.check_fields(&file.items);

        for (i, f) in self.free_fns.iter().enumerate() {
            if let Some(key) = operator_key(&f.name) {
                self.operators.entry(key).or_default().push(NodeId::Free(i));
            }

            if let Some(method) = trait_method(&f.name) {
                self.trait_methods.entry(method.into()).or_default().push(NodeId::Free(i));
            }
        }

        self.read_families(&file.families);
        // Function nodes: free functions and methods, callees first.
        let mut nodes: Vec<NodeId> = (0..self.free_fns.len()).map(NodeId::Free).collect();
        nodes.extend((0..self.method_defs.len()).map(NodeId::Method));
        nodes.extend((0..self.default_defs.len()).map(NodeId::Default));

        for &n in &nodes {
            let def = self.node_def(n);
            self.is_scheme = is_foreign(def);
            let st = self.node_self_ty(n, &def.span);
            self.self_ty.push(st.clone());
            let outer = if let NodeId::Method(i) = n { self.impl_params(i) } else { HashMap::new() };
            let t = self.def_mono_type(def, outer);

            if def.receiver.is_none() && !matches!(n, NodeId::Free(_)) {
                self.self_types.insert(def, st.clone());
            }

            // A `val` line fixes the type: a top-level one for a
            // function, the trait's for a method of a trait impl or a
            // default method.
            let val = match n {
                NodeId::Free(_) => self.vals.get(&def.name).copied(),
                NodeId::Method(i) => self.method_defs[i].2.as_ref().and_then(|tr| self.trait_val(tr, &def.name)),
                NodeId::Default(i) => self.trait_val(&self.default_defs[i].0.clone(), &def.name),
            };

            if let Some(v) = val {
                let vt = self.val_type(v, Some(st.clone()));
                self.agree_with_val(&vt, &t, v, def);
            } else if let NodeId::Method(i) = n {
                if let Some(tr) = self.method_defs[i].2.clone() {
                    self.agree_with_language(&tr, &t, &st, def);
                }
            }

            self.self_ty.pop();
            self.node_ty.insert(n, Scheme::mono(t));
        }

        self.is_scheme = false;
        // Constants before functions, which may read them. All they can call is the `from`
        // of a `distinct` type.
        for &n in &nodes {
            if self.only_wraps(n) {
                self.check_group(&[n]);
            }
        }

        for item in &file.items {
            if let Stmt::Const { name, ty, value, span } = item {
                self.in_constant = Some(name);
                let vt = self.constant(ty.as_ref(), value, span);
                self.scopes[0].insert(name.clone(), Binding { scheme: Scheme::mono(vt), auto_call: false });
            }
        }

        self.in_constant = None;
        self.check_impls();
        self.check_field_names(&file.items);
        self.check_endless(&file.items);

        for n in 0..self.free_fns.len() {
            let def = self.free_fns[n];
            self.scopes[0].insert(
                def.name.clone(),
                Binding { scheme: Scheme::mono(Ty::Error), auto_call: def.unit_param && def.params.is_empty() },
            );
        }

        for group in self.sccs(&nodes, &file.library) {
            if !group.iter().all(|n| self.checked.contains(n)) {
                self.check_group(&group);
            }
        }

        // Top-level statements, in order.
        for item in &file.items {
            match item {
                Stmt::Fns { .. }
                | Stmt::Struct(_)
                | Stmt::Enum(_)
                | Stmt::Impl(_)
                | Stmt::Trait(_)
                | Stmt::Type(_)
                | Stmt::Decl { .. }
                | Stmt::Mod { .. }
                | Stmt::Use { .. }
                | Stmt::Val(_)
                | Stmt::Const { .. } => {}
                other => {
                    self.ret.push(RetCtx { ret: Ty::Error, awaits: Awaits::Yes });
                    self.stmt(other);
                    self.ret.pop();
                }
            }
        }

        self.solve(true);
        self.finish();
    }

    pub(super) fn collect(&mut self, items: &'a [Stmt]) {
        for item in items {
            match item {
                Stmt::Struct(s) => {
                    let is_library = self.is_library(&s.span);
                    self.structs.insert(
                        s.name.clone(),
                        StructInfo {
                            params: s.generics.clone(),
                            fields: s.fields.iter().map(|(n, t)| (n.clone(), t)).collect(),
                            is_distinct: s.is_distinct,
                            is_library,
                        },
                    );
                }
                Stmt::Enum(e) => {
                    let variants = e
                        .variants
                        .iter()
                        .map(|v| VariantSig {
                            name: v.name.clone(),
                            payload: match &v.payload {
                                VariantPayload::None => vec![],
                                VariantPayload::Tuple(t) => t.clone(),
                                VariantPayload::Record(r) => r.iter().map(|f| f.1.clone()).collect(),
                            },
                            record: match &v.payload {
                                VariantPayload::Record(r) => Some(r.iter().map(|f| f.0.clone()).collect()),
                                _ => None,
                            },
                            from: v.from,
                        })
                        .collect();
                    let info = EnumInfo { at: e.span.start, params: e.generics.clone(), variants };
                    self.enums.insert(e.name.clone(), info);
                    self.impls.entry(e.name.clone()).or_default().extend(derived(&e.deriving));
                }
                Stmt::Trait(t) => {
                    let mut info =
                        TraitInfo { supers: &t.supers, vals: Vec::new(), bodies: Vec::new(), types: Vec::new() };
                    for it in &t.items {
                        match it {
                            Stmt::Val(v) => info.vals.push(v),
                            Stmt::Fns { fns, .. } => info.bodies.extend(fns.iter()),
                            Stmt::Type(t) => info.types.push(t),
                            _ => {}
                        }
                    }

                    for f in &info.bodies {
                        self.default_defs.push((t.name.clone(), f));
                    }

                    self.traits.insert(t.name.clone(), info);
                    let st = self.new_param("Self", vec![t.name.clone()]);
                    self.trait_self.insert(t.name.clone(), st);
                }
                Stmt::Val(v) => {
                    self.vals.insert(v.name.clone(), v);
                }
                _ => {}
            }

            if let Stmt::Struct(s) = item {
                self.impls.entry(s.name.clone()).or_default().extend(derived(&s.deriving));
            }
        }

        for item in items {
            match item {
                Stmt::Fns { fns, .. } => self.free_fns.extend(fns.iter()),
                Stmt::Impl(imp) => {
                    let Some(tname) = crate::eval::type_last_name(&imp.ty) else { continue };
                    let tr = imp.trait_name.as_ref().and_then(crate::eval::type_last_name);

                    if let Some(t) = &tr {
                        self.impls.entry(tname.clone()).or_default().push(t.clone());
                        let of = |arg: &String| imp.bounds.iter().find(|b| b.param == *arg);
                        let bounds = impl_args(imp).map(|a| of(&a).map_or(vec![], |b| b.traits.clone())).collect();
                        self.conditions.insert((tname.clone(), t.clone()), bounds);
                    }

                    self.impl_defs.push(imp);

                    for it in &imp.items {
                        if let Stmt::Type(TypeItem { name, ty: Some(ty), .. }) = it {
                            self.items.entry((tname.clone(), name.clone())).or_insert((imp, ty));
                        }

                        if let Stmt::Fns { fns, .. } = it {
                            for f in fns {
                                let id = NodeId::Method(self.method_defs.len());
                                self.method_defs.push((tname.clone(), f, tr.clone()));
                                self.method_impls.push(imp);

                                // Only the end of a value calls its destructor.
                                if tr.as_deref() != Some("Drop") {
                                    self.methods.entry(tname.clone()).or_default().push((f.name.clone(), id));

                                    if f.receiver == Some(Receiver::RefMut) {
                                        self.changing.insert(&f.name);
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// So that a name is found as fast in a big program as in a small one.
    fn index_names(&mut self) {
        for (i, f) in self.free_fns.iter().enumerate() {
            self.free_by_name.entry(&f.name).or_insert(i);
        }

        for (name, info) in &self.enums {
            for v in &info.variants {
                self.enums_with.entry(v.name.clone()).or_default().push(name.clone());
            }
        }
    }

    /// These traits, and every trait they build on.
    pub(super) fn with_supers(&self, traits: &[String]) -> Vec<String> {
        let mut all = traits.to_vec();
        let mut i = 0;

        while let Some(tr) = all.get(i) {
            let supers = self.traits.get(tr).map_or(&[][..], |t| t.supers);
            let mut new: Vec<String> = supers.iter().filter(|s| !all.contains(s)).cloned().collect();

            if tr == "Ord" && !all.iter().any(|t| t == "Eq") {
                new.push("Eq".into());
            }

            all.extend(new);
            i += 1;
        }

        all
    }

    pub(super) fn trait_val(&self, tr: &str, name: &str) -> Option<&'a ValDef> {
        self.traits.get(tr)?.vals.iter().find(|v| v.name == name).copied()
    }

    /// The type a `val` line gives, with `Self` as `self_ty`. Its own type
    /// parameters are rigid here; `val_member` instantiates them.
    pub(super) fn val_type(&mut self, v: &'a ValDef, self_ty: Option<Ty>) -> Ty {
        let mut map = HashMap::new();

        if let Some(st) = &self_ty {
            self.self_ty.push(st.clone());
        }

        self.new_params(&v.bounds, &mut map, &v.span);
        let mut params = Vec::new();

        if v.receiver.is_some() {
            params.push(FnParam { label: None, ty: self_ty.clone().unwrap_or(Ty::Error), optional: false });
        }

        for vp in &v.params {
            let ty = self.conv_type(&vp.ty, &map, &v.span);
            params.push(FnParam { label: vp.label.clone(), ty, optional: vp.default.is_some() });
        }

        // `val now : () -> Instant` takes `()`: no parameter.
        if params.len() == 1 && v.receiver.is_none() && matches!(params[0].ty, Ty::Tuple(ref t) if t.is_empty()) {
            params.clear();
        }

        let ret = self.conv_type(&v.ret, &map, &v.span);

        if self_ty.is_some() {
            self.self_ty.pop();
        }

        Ty::Fn(params, Box::new(ret))
    }

    pub(super) fn agree_with_val(&mut self, vt: &Ty, t: &Ty, v: &'a ValDef, def: &'a FnDef) {
        let (Ty::Fn(vp, _), Ty::Fn(dp, _)) = (vt, t) else { return };
        let by = if v.span == NOWHERE { "the trait" } else { "its `val` line" };
        let message = || format!("`{}` doesn't match {by}", def.name);

        if vp.len() != dp.len() {
            let e = self.error(
                "type-mismatch",
                &def.span,
                format!("`{}` takes {} parameter(s), but its `val` line lists {}", def.name, dp.len(), vp.len()),
            );
            e.notes.push((v.span.clone(), "the `val` line".into()));
            return;
        }

        if let Err((a, b)) = self.unify(vt, t, &v.span) {
            let (sa, sb) = (self.show(&a), self.show(&b));
            let e = self.error("type-mismatch", &def.span, message());
            e.label = Some(format!("this is `{sb}`"));
            e.notes.push((v.span.clone(), format!("this says `{sa}`")));

            if v.span == NOWHERE {
                e.help = Some(format!("it should be `{sa}`"));
            }
        }

        for (own, listed) in def.params.iter().zip(&v.params) {
            let Some(ty) = &own.ty else { continue };
            let lent = |t: &Type| if let Type::Ref { mutable, .. } = t { Some(*mutable) } else { None };

            if lent(ty) != lent(&listed.ty) {
                let e = self.error("type-mismatch", &def.span, message());
                e.notes.push((v.span.clone(), "the `val` line".into()));
                let (is, needed) = (crate::print::ty(ty), crate::print::ty(&listed.ty));
                e.help = Some(format!("it takes a `{is}` here, and {by} says `{needed}`"));
            }
        }
    }

    /// A function without `self` that a trait's `val` line gives the type `of`.
    pub(super) fn val_function(&mut self, v: &'a ValDef, of: &Ty, span: &Span) -> Ty {
        let t = self.val_of(v, of, span);

        if matches!(&t, Ty::Fn(params, _) if params.is_empty()) {
            return self.call(&t, vec![], span);
        }

        t
    }

    /// How many types a type with this name holds.
    pub(super) fn arity(&self, name: &str) -> usize {
        let own = self.structs.get(name).map(|s| s.params.len());
        own.or_else(|| self.enums.get(name).map(|e| e.params.len())).unwrap_or_else(|| builtin_arity(name))
    }

    /// The type of a trait's `val` line for the type `of`.
    fn val_of(&mut self, v: &'a ValDef, of: &Ty, span: &Span) -> Ty {
        let before = self.params.len() as u32;
        let t = self.val_type(v, Some(of.clone()));
        // Not a `T.Item` of the receiver, which is what it is there.
        let is_own = |p: &u32| self.params[*p as usize].of.as_ref().is_none_or(|(of, _)| *of >= before);
        let own: Vec<u32> = (before..self.params.len() as u32).filter(is_own).collect();
        self.instantiate(&Scheme { vars: vec![], params: own, ty: t }, span)
    }

    /// A method found through a trait's `val` line, on a receiver of type
    /// `recv`.
    pub(super) fn val_member(&mut self, v: &'a ValDef, recv: &Ty, span: &Span) -> Ty {
        let Ty::Fn(params, ret) = self.val_of(v, recv, span) else { return Ty::Error };

        if v.receiver.is_none() {
            self.error("type-mismatch", span, format!("`{}` has no `self`: call it on the type", v.name));
            return Ty::Error;
        }

        let rest: Vec<FnParam> = params[1..].to_vec();

        if rest.is_empty() {
            return *ret;
        }

        Ty::Fn(rest, ret)
    }

    /// A trait that only an `impl` gives a type.
    fn is_own_trait(&self, tr: &str) -> bool {
        self.traits.contains_key(tr) && !matches!(tr, "Eq" | "Ord" | "Default")
    }

    /// Whether `ty` implements trait `tr`: None while the type is unknown.
    pub(super) fn implements(&self, ty: &Ty, tr: &str) -> Option<bool> {
        // `<` on its own: an order, maybe partial. Floats have one (only
        // `==` is missing); `sort` and `max` need `Ord`, which they don't.
        if tr == "Compare" {
            let is_float = matches!(self.resolve(ty), Ty::Con(ref n, _) if FLOATS.contains(&n.as_str()))
                || matches!(self.resolve(ty), Ty::Var(v) if matches!(self.vars[v as usize].kind, Kind::Float | Kind::Num));
            return if is_float { Some(true) } else { self.implements(ty, "Ord") };
        }

        let every = |answers: &mut dyn Iterator<Item = Option<bool>>| {
            answers.fold(Some(true), |all, one| match (all, one) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (None, _) | (_, None) => None,
                _ => Some(true),
            })
        };
        let all = |c: &Self, args: &[Ty]| every(&mut args.iter().map(|a| c.implements(a, tr)));
        let int_traits = ["Eq", "Ord", "Hash", "Copy", "Clone", "Debug", "Display", "Default"];
        let float_traits = ["Copy", "Clone", "Debug", "Display", "Default"];

        if tr == ATOMIC {
            return match self.resolve(ty) {
                Ty::Error => Some(true),
                Ty::Var(v) => match self.vars[v as usize].kind {
                    Kind::Int => Some(true),
                    Kind::Float => Some(false),
                    _ => None,
                },
                Ty::Con(n, _) => Some(n == "bool" || INTS.contains(&n.as_str()) && !n.ends_with("128")),
                _ => Some(false),
            };
        }

        if let Ty::Con(n, _) = self.resolve(ty) {
            if let Some(fits) = lanes::fits(&n, tr) {
                return Some(fits);
            }

            if lanes(&n).is_some() {
                return Some(matches!(tr, "Copy" | "Clone" | "Debug"));
            }
        }

        match self.resolve(ty) {
            Ty::Error => Some(true),
            Ty::Var(_) if self.is_own_trait(tr) => None,
            Ty::Var(v) => match self.vars[v as usize].kind {
                Kind::Int => Some(int_traits.contains(&tr)),
                Kind::Float => Some(float_traits.contains(&tr)),
                Kind::Num if float_traits.contains(&tr) => Some(true),
                _ => None,
            },
            Ty::Param(p) => {
                let bounds = self.with_supers(&self.params[p as usize].bounds);
                Some(tr == "Debug" || bounds.iter().any(|b| b == tr))
            }
            Ty::Fn(..) => Some(matches!(tr, "Debug" | "Clone" | "Copy")),
            Ty::Tuple(items) => {
                if tr == "Display" {
                    Some(items.is_empty())
                } else {
                    all(self, &items)
                }
            }
            Ty::Con(n, args) => {
                let n = n.as_str();
                let has = |t: &str| self.impls.get(n).is_some_and(|v| v.iter().any(|x| x == t));

                if has(tr) {
                    let Some(bounds) = self.conditions.get(&(n.into(), tr.into())) else {
                        let marker = self
                            .structs
                            .get(n)
                            .is_some_and(|s| s.fields.iter().all(|(_, t)| !crate::lower::mentions(t, &s.params)));
                        return if n.starts_with("Rust.") || marker { Some(true) } else { all(self, &args) };
                    };
                    let fits =
                        |(a, bounds): (_, &Vec<String>)| every(&mut bounds.iter().map(|tr| self.implements(a, tr)));
                    return every(&mut args.iter().zip(bounds).map(fits));
                }

                if self.is_own_trait(tr) {
                    return Some(false);
                }

                if INTS.contains(&n) || n == "bool" || n == "char" {
                    Some(int_traits.contains(&tr))
                } else if FLOATS.contains(&n) {
                    Some(float_traits.contains(&tr))
                } else if n == "String" {
                    Some(tr != "Copy")
                } else if matches!(n, "Vector" | "Map" | "Option" | "Result" | "Range") {
                    match tr {
                        "Default" => Some(!matches!(n, "Result" | "Range")),
                        "Display" => Some(false),
                        "Copy" if matches!(n, "Vector" | "Map") => Some(false),
                        "Ord" | "Hash" if n == "Map" => Some(false),
                        _ => all(self, &args),
                    }
                } else if is_dyn(n) {
                    Some(tr == "Debug")
                } else if matches!(n, "Atomic" | MUT_BORROW) {
                    Some(tr == "Debug")
                } else if self.structs.contains_key(n) || self.enums.contains_key(n) {
                    match tr {
                        "Debug" => Some(true),
                        "Clone" if has("Copy") => self.implements(ty, "Copy"),
                        _ => Some(false),
                    }
                } else {
                    // A type the checker doesn't know yet (`Io.Error`).
                    Some(true)
                }
            }
        }
    }

    /// The type argument that keeps `ty` from having `tr`, and what it lacks.
    fn missing_in(&self, ty: &Ty, tr: &str) -> Option<(Ty, String)> {
        let Ty::Con(n, args) = ty else { return None };

        if !self.impls.get(n)?.iter().any(|t| t == tr) {
            return None;
        }

        let derived = vec![vec![tr.to_string()]; args.len()];
        let bounds = self.conditions.get(&(n.clone(), tr.to_string())).unwrap_or(&derived);
        let needs = args.iter().zip(bounds).flat_map(|(a, traits)| traits.iter().map(move |tr| (a, tr)));
        let (arg, tr) = needs.into_iter().find(|(a, tr)| self.implements(a, tr) == Some(false))?;
        let arg = self.resolve(arg);
        Some(self.missing_in(&arg, tr).unwrap_or((arg, tr.clone())))
    }

    pub(super) fn impl_error(&mut self, ty: &Ty, tr: &str, span: &Span, param: Option<u32>) {
        let t = self.show(ty);

        if tr == ATOMIC {
            let e = self.error("atomic-type", span, format!("an `Atomic` can't hold a `{t}`"));
            e.help = Some("it holds an integer or a `bool`, which the processor can change in one step".into());
            return;
        }

        if lanes::fits("", tr).is_some() {
            self.error("type-mismatch", span, format!("this needs lanes with {tr}, found `{t}`"));
            return;
        }

        let rt = self.resolve(ty);

        let user = match &rt {
            Ty::Con(n, _) if self.structs.contains_key(n) => Some(("struct", n.clone())),
            Ty::Con(n, _) if self.enums.contains_key(n) => Some(("enum", n.clone())),
            _ => None,
        };

        let is_float = matches!(&rt, Ty::Con(n, _) if FLOATS.contains(&n.as_str()))
            || matches!(&rt, Ty::Var(v) if self.vars[*v as usize].kind == Kind::Float);
        let is_param = matches!(rt, Ty::Param(_));
        let bounds = if let Ty::Param(p) = &rt { self.params[*p as usize].bounds.as_slice() } else { &[] };

        // A bound that is no trait has told so.
        if bounds.iter().map(String::as_str).chain([tr]).any(|b| self.errors.iter().any(|e| e.message == no_trait(b))) {
            return;
        }

        // `Held<Plain>` would have it if `Plain` had what the `impl` asks.
        if let Some((part, needed)) = self.missing_in(&rt, tr) {
            let (part, message) = (self.show(&part), format!("`{t}` doesn't implement `{tr}`"));
            let e = self.error("missing-impl", span, message);
            e.help = Some(format!("it would if `{part}` implemented `{needed}`"));
            return;
        }

        if let Some(p) = param {
            let pname = self.params[p as usize].name.clone();
            let e = self.error(
                "missing-impl",
                span,
                format!("`{t}` doesn't implement `{tr}`, which this call needs (`{pname}: {tr}`)"),
            );
            e.help = match user {
                Some((kind, n)) if kind == "struct" && DERIVABLE.contains(&tr) => {
                    Some(format!("derive it: `struct {n} deriving {tr}`"))
                }
                Some((_, n)) => Some(format!("add `impl {tr} for {n}`")),
                None if is_float && tr == "Ord" => Some(FLOAT_ORDER.into()),
                None => None,
            };
            return;
        }

        let (message, help) = match tr {
            "Eq" if is_float => ("floats have no `==`".to_string(), Some("use `.ieee_eq` or compare with a tolerance".to_string())),
            "Eq" => (format!("`{t}` has no `==`"), None),
            "Compare" => (format!("`{t}` can't be compared with `<`"), None),
            "Ord" if is_float => (format!("`{t}` has no total order"), Some(FLOAT_ORDER.to_string())),
            "Ord" => (format!("`{t}` has no order"), None),
            "Display" => (
                format!("`{t}` has no `Display`, so `#{{…}}` can't show it"),
                Some(match &user {
                    Some((_, n)) if n != "Option" && n != "Result" => format!("implement it, `impl Display for {n}` with `let fmt &self = …`, or ask for debug output: `#{{…:?}}`"),
                    _ => "ask for debug output: `#{…:?}`".to_string(),
                }),
            ),
            _ => (format!("`{t}` doesn't implement `{tr}`"), None),
        };

        let tr = if tr == "Compare" { "Ord" } else { tr };
        let help = help.or_else(|| match (&user, is_param) {
            (Some((_, n)), _) if self.is_own_trait(tr) => Some(format!("add `impl {tr} for {n}`")),
            (Some((kind, n)), _) => Some(format!("derive it: `{kind} {n} deriving {tr}`")),
            (None, true) => Some(format!("add the bound to the type parameter: `<{t}: {tr}>`")),
            _ => None,
        });
        let e = self.error("missing-impl", span, message);
        e.help = help;
    }

    pub(super) fn need(&mut self, ty: &Ty, tr: &str, span: &Span) {
        self.deferred.push(Deferred::Impl { ty: ty.clone(), tr: tr.to_string(), span: span.clone(), param: None });
    }

    pub(super) fn node_def(&self, n: NodeId) -> &'a FnDef {
        match n {
            NodeId::Free(i) => self.free_fns[i],
            NodeId::Method(i) => self.method_defs[i].1,
            NodeId::Default(i) => self.default_defs[i].1,
        }
    }

    pub(super) fn node_self_ty(&mut self, n: NodeId, span: &Span) -> Ty {
        match n {
            NodeId::Free(_) => Ty::Error,
            NodeId::Default(i) => self.trait_self[&self.default_defs[i].0].clone(),
            NodeId::Method(i) => {
                let tname = self.method_defs[i].0.clone();
                let nparams = self.arity(&tname);
                let names = self.impl_params(i);
                let imp = self.method_impls[i];
                let written: &[Type] = if let Type::Path { args, .. } = &imp.ty { args } else { &[] };
                let mut args: Vec<Ty> = written.iter().map(|t| self.conv_arg(&tname, t, &names, span)).collect();
                args.truncate(nparams);

                while args.len() < nparams {
                    args.push(self.fresh(Kind::Any, span));
                }

                Ty::Con(tname, args)
            }
        }
    }

    /// `impl<T: Eq> Set<T>`: the parameters are rigid in the methods, which
    /// know only what the bounds say.
    pub(super) fn impl_params(&mut self, method: usize) -> HashMap<String, Ty> {
        let imp = self.method_impls[method];

        if let Some(m) = self.impl_params.get(&(imp as *const _)) {
            return m.clone();
        }

        let mut map = HashMap::new();
        self.new_params(&imp.bounds, &mut map, &imp.span);
        let mut letters = Vec::new();
        collect_letters(&imp.ty, &mut |l| letters.push(l.to_string()));

        for l in letters {
            if !map.contains_key(&l) {
                let t = self.new_param(&l, Vec::new());
                map.insert(l, t);
            }
        }

        self.impl_params.insert(imp, map.clone());
        map
    }

    /// A function's type before its body is read: annotations where they
    /// are written, fresh variables elsewhere. A receiver is the first
    /// parameter.
    pub(super) fn def_mono_type(&mut self, def: &'a FnDef, outer: HashMap<String, Ty>) -> Ty {
        let mut generics = outer;

        for g in def.generics.iter().filter(|g| !def.bounds.iter().any(|b| b.param == **g)) {
            let p = self.new_param(g, Vec::new());
            generics.insert(g.clone(), p);
        }

        self.new_params(&def.bounds, &mut generics, &def.span);
        let mut params = Vec::new();

        if def.receiver.is_some() {
            let s = self.self_ty.last().cloned().unwrap_or(Ty::Error);
            params.push(FnParam { label: None, ty: s, optional: false });
        }

        for p in &def.params {
            let ty = match &p.ty {
                Some(t) => self.conv_type(t, &generics, &p.pat.span),
                None => self.fresh(Kind::Any, &p.pat.span),
            };

            params.push(FnParam { label: p.label.clone(), ty, optional: p.default.is_some() });
        }

        let ret = match &def.ret {
            Some(t) => self.conv_type(t, &generics, &def.span),
            None => self.fresh(Kind::Any, &def.span),
        };

        let ret = if def.is_async { future(ret) } else { ret };
        self.fn_generics.insert(def, generics);
        Ty::Fn(params, Box::new(ret))
    }

    /// Functions that call each other, or only one.
    fn check_group(&mut self, group: &[NodeId]) {
        for &n in group {
            self.check_node(n);
        }

        self.solve(false);
        self.settle_items(true);
        self.solve(false);
        self.settle_logic();

        for &n in group {
            let t = self.node_ty[&n].ty.clone();
            let s = self.generalize(&t);
            self.node_ty.insert(n, s);
            self.checked.insert(n);
        }
    }

    /// Is it the `from` that a `distinct` type gets by itself?
    fn only_wraps(&self, n: NodeId) -> bool {
        let NodeId::Method(i) = n else { return false };
        let (of, def, _) = &self.method_defs[i];
        let is_ours = self.library.iter().any(|part| part.contains(&def.span.start));
        def.name == "from" && is_ours && self.structs.get(of).is_some_and(|s| s.is_distinct)
    }

    pub(super) fn check_node(&mut self, n: NodeId) {
        let def = self.node_def(n);
        let is_of_dyn = matches!(n, NodeId::Method(i) if is_dyn(&self.method_defs[i].0));

        if is_of_dyn || crate::rust_crates::is_foreign(def) {
            return;
        }

        let Ty::Fn(params, ret) = self.node_ty[&n].ty.clone() else { return };

        let self_ty = match (&n, def.receiver.is_some()) {
            (NodeId::Method(_) | NodeId::Default(_), true) => params[0].ty.clone(),
            (NodeId::Default(i), false) => self.trait_self[&self.default_defs[*i].0].clone(),
            (NodeId::Method(i), false) => {
                let s = def.span.clone();
                self.node_self_ty(NodeId::Method(*i), &s)
            }
            _ => Ty::Error,
        };

        self.self_ty.push(self_ty);
        self.check_fn_body(def, &params, &ret);
        self.self_ty.pop();
    }

    pub(super) fn constant(&mut self, ty: Option<&Type>, value: &'a Expr, span: &Span) -> Ty {
        let vt = self.infer(value);

        if let Some(t) = ty {
            let at = self.conv_type(t, &HashMap::new(), span);
            self.expect(&at, &vt, &value.span);
        }

        self.note_open(Place::Constant(value.span.start), span, &vt);
        vt
    }

    pub(super) fn check_fn_body(&mut self, def: &'a FnDef, params: &[FnParam], ret: &Ty) {
        // What a `return` gives.
        let ret = match ret {
            Ty::Con(n, awaited) if def.is_async && n == ASYNC => &awaited[0],
            ret => ret,
        };

        self.scopes.push(HashMap::new());
        let jumps = std::mem::replace(&mut self.jumps, Jumps::OutsideLoops);
        self.generics.push(self.fn_generics.get(&(def as *const _)).cloned().unwrap_or_default());
        let mut i = 0;

        if def.receiver.is_some() {
            let t = params[0].ty.clone();
            self.bind("self", t);
            i = 1;
        }

        self.note_generics(def, params, ret);
        let mut names: Vec<String> = Vec::new();

        for (n, (p, fp)) in def.params.iter().zip(params[i..].iter()).enumerate() {
            if let Some(d) = &p.default {
                let dt = self.infer(d);
                self.expect(&fp.ty, &dt, &d.span);
            }

            let place = if p.label.is_some() { Place::Label } else { Place::Parameter };
            self.note_open(place, &p.pat.span, &fp.ty);
            self.note_promised(def, n);
            let mut binds = Vec::new();
            self.pat(&p.pat, &fp.ty, &mut binds);
            let help = "take the value by a name, and `match` it in the body";
            self.only_patterns.push(OnlyPattern { pat: &p.pat, ty: fp.ty.clone(), help });

            for (n, _) in &binds {
                if names.contains(n) {
                    self.error("duplicate-name", &p.pat.span, format!("two parameters are named `{n}`"));
                }
            }

            names.extend(binds.iter().map(|b| b.0.clone()));
            self.bind_all(binds, &p.pat.span);
        }

        self.note_result(def, ret);
        let fallible = crate::eval::fn_is_fallible(def);
        let is_script = crate::lower::is_script(def);
        self.is_async |= def.is_async;

        let awaits = match def.is_async {
            true => Awaits::Yes,
            false if is_script => Awaits::AtTop,
            false => Awaits::No,
        };

        self.ret.push(RetCtx { ret: ret.clone(), awaits });
        let known = self.errors.len();
        let body = self.infer(&def.body);

        if let ExprKind::Block(stmts) = &def.body.kind {
            self.offer_drop(stmts, &def.params, known);
        }

        self.no_last_return(&def.body);

        // A fallible body that ends in a statement ends with `Ok ()`.
        if fallible && matches!(self.resolve(&body), Ty::Tuple(ref t) if t.is_empty()) {
            let e = self.fresh(Kind::Any, &def.span);
            let r = Ty::Con("Result".into(), vec![unit(), e]);
            self.expect(ret, &r, &def.body.span);
        } else {
            let span = last_expr_span(&def.body);
            let lacks_ok = self.wrapper(ret, &body) == Some("Ok");
            let known = self.errors.len();
            self.expect(ret, &body, &span);

            if let Some(e) = self.errors.get_mut(known).filter(|_| lacks_ok) {
                let mut edits = Vec::new();
                put_in_ok(&def.body, &mut edits);
                e.fix = Some(Fix { applies: Applies::Machine, edits });
            }

            let is_main = def.name == "main";

            if def.ret.is_none() && (def.is_async || is_main) && self.is_future(&body) {
                self.unused_future(&span, "run it with `await`: the function gives its result, not another future");
            }
        }

        // `main` can pass on errors of any kind.
        if let Ty::Con(name, args) = self.resolve(ret) {
            if fallible && def.name == "main" && name == "Result" && matches!(self.resolve(&args[1]), Ty::Var(_)) {
                self.expect(&args[1], &con("Error"), &def.span);
            }
        }

        self.jumps = jumps;
        self.generics.pop();
        self.ret.pop();
        self.scopes.pop();
    }
}

/// Writes an `Ok` around each value that a body can end with.
fn put_in_ok(e: &Expr, edits: &mut Vec<Edit>) {
    match &e.kind {
        ExprKind::Block(stmts) => {
            if let Some(Stmt::Expr(last)) = stmts.last() {
                put_in_ok(last, edits);
            }
        }
        ExprKind::If { then, else_: Some(or), .. } | ExprKind::IfLet { then, else_: Some(or), .. } => {
            put_in_ok(then, edits);
            put_in_ok(or, edits);
        }
        ExprKind::Match { arms, .. } => arms.iter().for_each(|arm| put_in_ok(&arm.body, edits)),
        kind => {
            let is_one_word =
                matches!(kind, ExprKind::Name(_) | ExprKind::Int(..) | ExprKind::Str(_) | ExprKind::Tuple(_));
            let (open, close) = if is_one_word { ("Ok ", "") } else { ("Ok (", ")") };
            edits.push(Edit { span: e.span.start..e.span.start, new: open.into(), from: None, after: None });
            edits.push(Edit { span: e.span.end..e.span.end, new: close.into(), from: None, after: None });
        }
    }
}

pub(super) fn collect_letters(t: &Type, f: &mut impl FnMut(&str)) {
    match t {
        Type::Path { segments, args } => {
            if segments.len() == 1 && segments[0].len() == 1 && segments[0].chars().all(|c| c.is_ascii_uppercase()) {
                f(&segments[0]);
            }

            args.iter().for_each(|a| collect_letters(a, f));
        }
        Type::Dyn(_) => {}
        Type::Ref { inner, .. } | Type::Ptr { inner, .. } | Type::Slice(inner) | Type::Option(inner) => {
            collect_letters(inner, f)
        }
        Type::Array { elem, .. } => collect_letters(elem, f),
        Type::Tuple(items) => items.iter().for_each(|a| collect_letters(a, f)),
        Type::Fn { params, ret } => {
            params.iter().for_each(|a| collect_letters(a, f));
            collect_letters(ret, f);
        }
        Type::Infer => {}
    }
}

/// Tarjan's algorithm; components come out callees first.
pub(super) fn tarjan(n: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct St<'e> {
        edges: &'e [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(s: &mut St, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on[v] = true;

        for &w in &s.edges[v].clone() {
            if s.index[w].is_none() {
                visit(s, w);
                s.low[v] = s.low[v].min(s.low[w]);
            } else if s.on[w] {
                s.low[v] = s.low[v].min(s.index[w].unwrap());
            }
        }

        if s.low[v] == s.index[v].unwrap() {
            let mut comp = Vec::new();

            loop {
                let w = s.stack.pop().unwrap();
                s.on[w] = false;
                comp.push(w);

                if w == v {
                    break;
                }
            }

            comp.sort();
            s.out.push(comp);
        }
    }
    let mut s =
        St { edges, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: vec![], next: 0, out: vec![] };
    for v in 0..n {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }

    s.out
}

/// How many types a built-in type holds.
fn builtin_arity(name: &str) -> usize {
    match name {
        "Vector" | "Option" | "Range" | "MutPtr" | "ConstPtr" => 1,
        "Map" | "Result" => 2,
        _ => 0,
    }
}

/// What a type of another language is called here.
fn elsewhere(name: &str) -> Option<&'static str> {
    Some(match name.to_lowercase().as_str() {
        "int" | "integer" | "long" => "i64",
        "float" | "double" => "f64",
        "string" | "text" => "String",
        "boolean" => "bool",
        "vec" | "list" | "array" | "slice" => "Vector",
        "hashmap" | "dict" | "dictionary" | "hash" => "Map",
        "hashset" => "Set",
        "void" | "unit" => "()",
        _ => return None,
    })
}

/// The linker writes an `impl Default`, so that one isn't derived any more.
fn derived(deriving: &[String]) -> impl Iterator<Item = String> + '_ {
    deriving.iter().filter(|tr| *tr != "Default").cloned()
}

/// `Eq, Ord and Hash`
fn list(names: &[impl AsRef<str>]) -> String {
    let names: Vec<&str> = names.iter().map(|n| n.as_ref()).collect();

    match names.split_last() {
        Some((last, others)) if !others.is_empty() => format!("{} and {last}", others.join(", ")),
        _ => names.concat(),
    }
}

/// The first three, and how many more there are: `A, B, C and 7 others`. A long program
/// must not make an error long.
pub(super) fn few(names: &[String]) -> String {
    match names.len() {
        0..=3 => list(names),
        4 => format!("{} and one other", names[..3].join(", ")),
        all => format!("{} and {} others", names[..3].join(", "), all - 3),
    }
}

/// Stands for a `&mut T` where its copies matter.
const MUT_BORROW: &str = "&mut";

/// `ty`, written as `t`, with its borrows: a `&` can be copied, whatever it
/// points to, and a `&mut` can't.
fn as_copied(t: &Type, ty: &Ty) -> Ty {
    match (t, ty) {
        (Type::Ref { mutable, .. }, _) => {
            if *mutable {
                con(MUT_BORROW)
            } else {
                unit()
            }
        }
        (Type::Option(t) | Type::Array { elem: t, .. } | Type::Slice(t), Ty::Con(n, args)) => {
            Ty::Con(n.clone(), args.iter().map(|ty| as_copied(t, ty)).collect())
        }
        (Type::Path { args: ts, .. }, Ty::Con(n, args)) if ts.len() == args.len() => {
            Ty::Con(n.clone(), ts.iter().zip(args).map(|(t, ty)| as_copied(t, ty)).collect())
        }
        (Type::Tuple(ts), Ty::Tuple(tys)) => Ty::Tuple(ts.iter().zip(tys).map(|(t, ty)| as_copied(t, ty)).collect()),
        _ => ty.clone(),
    }
}

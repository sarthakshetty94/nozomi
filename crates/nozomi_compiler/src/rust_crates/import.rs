//! The items of a crate as Nozomi declarations.
//!
//! Only what a program can reach is read: the items it names, the types in
//! their signatures, and the methods whose names appear in the program.

use super::cargo::{find_manifest, rust, std_docs, CratesFor, Package};
use super::docs::{id, ids, inner, name, Declared, Docs, Id, SEEN};
use super::*;
use crate::ast::*;
use crate::json::Json;
use std::collections::HashSet;
use std::path::Path as File;
use std::rc::Rc;

/// Why something can't be used, for the message of an error.
type Refused = String;

/// An error for a `use` line: a message and a help line.
pub type Problem = (String, Option<String>);

pub enum Found {
    Function(String),
    Struct(String),
    /// An enum or a trait.
    Type(String),
    /// Another name for a type: its parameters, and what it stands for.
    Alias(String, Vec<String>, Type),
}

pub struct Importer {
    /// The file the program starts at.
    program: String,
    /// The folders and the `package.toml` of the packages it uses.
    others: Vec<(PathBuf, String)>,
    crates_for: CratesFor,
    package: Option<Package>,
    /// There is no Rust, or Cargo couldn't build the crates, and an error says so.
    pub failed: bool,
    docs: HashMap<String, Rc<Docs>>,
    /// A help line, once `rustdoc` wrote something newer than Nozomi knows.
    pub newer_docs: Option<String>,
    crates: Crates,
    /// The Nozomi name of each type, by where it was declared.
    names: HashMap<Vec<String>, String>,
    /// Where each type is described, by its Nozomi name.
    homes: HashMap<String, (Rc<Docs>, Id)>,
    queue: Vec<Pending>,
    /// The names in the brackets of each `dyn Trait`.
    objects: HashMap<String, Vec<String>>,
    /// The traits the program names: their methods work on Nozomi's types too.
    traits: Vec<Pending>,
    /// The impls of operators that are done, by crate.
    operators: HashSet<(String, Id)>,
    /// The traits that types of the program derive.
    derived: Vec<(String, Pending)>,
    /// How many each operator has.
    versions: HashMap<String, usize>,
    items: Vec<Stmt>,
    /// The types that the program names.
    named: HashSet<String>,
    shapes: HashMap<String, Type>,
    /// See `File::rust_traits`.
    asked: HashMap<String, Vec<Having>>,
    /// What the parameters stand for that a type here leaves out: the `S` of an
    /// `IndexSet<T, S>`.
    usual: HashMap<String, RustTy>,
    /// Methods that can't be used, by full name, and why.
    refused: HashMap<String, Refused>,
    /// The `use` line being read.
    span: Span,
    /// The crates that a listed one shows as its own: `clap_builder`, and the
    /// `clap` it is seen in.
    seen_in: HashMap<String, String>,
}

#[derive(Default)]
pub struct Imported {
    pub items: Vec<Stmt>,
    pub refused: HashMap<String, Refused>,
    /// The types that the program never names.
    pub unnamed: HashSet<String>,
    pub shapes: HashMap<String, Type>,
    pub asked: HashMap<String, Vec<Having>>,
    pub crates: Crates,
}

/// The methods of a type that are done: the trait of each version, and the kind
/// of the type it is for.
type Taken = HashMap<String, Vec<(Option<Id>, RustTy)>>;

/// A module of a crate, and where its names are.
#[derive(Clone)]
pub struct RustModule {
    pub path: Vec<String>,
    docs: Rc<Docs>,
    at: String,
}

struct Pending {
    name: String,
    docs: Rc<Docs>,
    id: Id,
    span: Span,
}

/// Where a value is of which only its traits are known.
enum Held {
    /// `lent`: it borrows from something.
    Boxed { lent: bool },
    /// Behind the `&` of a `&dyn Shape`.
    Behind,
}

/// What the names in a signature mean.
#[derive(Clone)]
struct Scope {
    docs: Rc<Docs>,
    self_ty: Option<RustTy>,
    types: HashMap<String, RustTy>,
    /// `Self::Item`
    associated: HashMap<String, RustTy>,
    /// `impl Trait` is allowed here, and is one type that the caller can't name.
    is_result: bool,
    /// The `'t` of an `impl Words<'t>`: what a `Self` borrows from.
    lifetimes: Vec<String>,
}

/// A trait bound: the trait's name, its number and what is in its brackets.
struct Bounded<'j> {
    trait_: String,
    id: Option<Id>,
    args: Option<&'j Json>,
}

/// Traits whose methods Nozomi has its own way to call. `Borrow` would hide
/// the `borrow` of a `RefCell` in an `Rc`.
const OWN_WAY: &[&str] = &[
    "Clone",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Hash",
    "Debug",
    "Display",
    "Drop",
    "Error",
    "Borrow",
    "BorrowMut",
];
/// Types of Rust's library that Nozomi has its own for.
const OWN_TYPES: &[(&str, &str)] = &[
    ("String", "String"),
    ("Vec", "Vector"),
    ("Option", "Option"),
    ("Result", "Result"),
    ("HashMap", "Map"),
    ("Range", "Range"),
    ("Path", "String"),
    ("PathBuf", "String"),
    ("OsStr", "String"),
    ("OsString", "String"),
];
const STD: &[&str] = &["core", "alloc", "std"];
/// Traits of Rust's library that the checker knows for Nozomi's own types.
const ASKED_OF_STD: &[&str] = &[
    "Copy",
    "Display",
    "Eq",
    "Fn",
    "FnMut",
    "FnOnce",
    "Hash",
    "IntoIterator",
    "Iterator",
    "Ord",
    "PartialEq",
    "PartialOrd",
    "ToString",
];
/// Traits that say something about a value, and give it no methods.
const AUTO: &[&str] = &["Send", "Sync", "Unpin", "UnwindSafe", "RefUnwindSafe", "Sized"];

impl Importer {
    pub fn new(program: &str, others: Vec<(PathBuf, String)>, crates_for: CratesFor) -> Importer {
        Importer {
            program: program.into(),
            others,
            crates_for,
            package: None,
            failed: false,
            docs: HashMap::new(),
            newer_docs: None,
            crates: Crates::default(),
            names: HashMap::new(),
            homes: HashMap::new(),
            queue: Vec::new(),
            objects: HashMap::new(),
            traits: Vec::new(),
            operators: HashSet::new(),
            derived: Vec::new(),
            versions: HashMap::new(),
            items: Vec::new(),
            named: HashSet::new(),
            shapes: HashMap::new(),
            asked: HashMap::new(),
            usual: HashMap::new(),
            refused: HashMap::new(),
            span: 0..0,
            seen_in: HashMap::new(),
        }
    }

    /// Build the crates of the package that the program is in.
    fn build(&mut self) -> Result<(), Problem> {
        let Some(manifest) = find_manifest(File::new(&self.program)) else {
            return Err((
                "there is no `package.toml` that says which Rust crates to use".into(),
                Some("add one next to the program, with a line for each crate: `[rust]` and `regex = \"1\"`".into()),
            ));
        };
        let package = Package::build(manifest, &self.others, &self.crates_for)?;
        self.crates.libraries = package.libraries.clone();
        self.package = Some(package);
        Ok(())
    }
    /// Does `[rust]` list this crate?
    fn lists(&self, krate: &str) -> bool {
        self.package.as_ref().is_some_and(|p| p.names().any(|n| n == krate))
    }

    /// What `rustdoc` says about a crate that the program names.
    fn listed(&mut self, krate: &str) -> Result<Rc<Docs>, Problem> {
        if matches!(krate, "core" | "alloc") {
            return Err((format!("`Rust.{krate}` is a part of `Rust.std`"), Some("write `Rust.std`".into())));
        }

        if let Err(problem) = rust() {
            self.failed = true;
            return Err((problem, None));
        }

        if krate != "std" && self.package.is_none() {
            self.build().inspect_err(|_| self.failed = true)?;
        }

        if krate != "std" && !self.lists(krate) {
            return Err((
                format!("`package.toml` doesn't list a Rust crate `{krate}`"),
                Some(format!("add it under `[rust]`, as in `{krate} = \"1\"`")),
            ));
        }

        let docs = self.docs(krate).map_err(|e| (format!("`rustdoc` can't read the crate `{krate}`:\n{e}"), None))?;

        for (path, whole) in &docs.whole {
            let of = whole.split("::").next().unwrap_or_default();

            if !self.lists(of) && !STD.contains(&of) {
                self.seen_in.entry(whole.clone()).or_insert(path.clone());
            }
        }

        Ok(docs)
    }
    /// Where `clap::Arg` is, if `clap` only shows it: `clap_builder::Arg`.
    fn behind_star(&mut self, docs: &Docs, path: &str) -> Option<(Rc<Docs>, String)> {
        for (seen, whole) in &docs.whole {
            let Some(rest) = path.strip_prefix(seen.as_str()).filter(|r| r.starts_with("::")) else { continue };
            let there = format!("{whole}{rest}");
            let Ok(other) = self.docs(whole.split("::").next().unwrap_or_default()) else { continue };

            if !other.at(&there).is_empty() {
                return Some((other, there));
            }
        }

        None
    }
    /// The path of an item that the program can write.
    fn as_seen(&self, path: String) -> String {
        let seen = self.seen_in.iter().find_map(|(whole, seen)| {
            let rest = path.strip_prefix(whole.as_str()).filter(|r| r.starts_with("::"))?;
            Some(format!("{seen}{rest}"))
        });
        seen.unwrap_or(path)
    }

    /// The derive that `serde.Serialize` names, as Rust writes it. `of` is the type
    /// that has it, which gets the functions of the trait unless it is generic.
    pub fn derive(
        &mut self,
        path: &[&str],
        of: Option<&str>,
        span: &Span,
        helpers: &mut HashSet<String>,
    ) -> Result<String, Problem> {
        self.span = span.clone();
        let (krate, short) = (path[0], path[path.len() - 1]);
        let full = format!("Rust.{}", path.join("."));

        if krate == "std" {
            return Err((
                format!("`{full}` can't be derived"),
                Some(format!("Nozomi has its own: `deriving {short}`")),
            ));
        }

        let docs = self.listed(krate)?;
        let rust = path.join("::");

        let (there, at) = match docs.at(&rust) {
            [] => self.behind_star(&docs, &rust).unwrap_or((docs, rust.clone())),
            _ => (docs, rust.clone()),
        };

        let found = there.at(&at);
        let is = |kind: &str, id: Id| there.declared(id).is_some_and(|d| d.kind == kind);
        let mut read = |item: &Json| {
            let (kind, about) = inner(item);

            if kind != "proc_macro" || about.get("kind").and_then(Json::str) != Some("derive") {
                return false;
            }

            if let Some(attrs) = about.get("helpers") {
                helpers.extend(attrs.items().iter().filter_map(Json::str).map(String::from));
            }

            true
        };
        let declared = found.iter().find(|id| is("proc_derive", **id));
        let known = declared
            .and_then(|id| self.origin(&there, *id).ok())
            .is_some_and(|(docs, id)| docs.item(id).is_some_and(&mut read));
        // A re-export may be hidden from rustdoc.
        let mut is_hidden = |s: &mut Self| {
            let macros = s.package.as_ref().map(|p| p.macros_of(krate)).unwrap_or_default();
            macros.iter().any(|m| {
                let Ok(docs) = s.docs(m) else { return false };
                let found = docs.at(&format!("{m}::{short}")).iter().filter_map(|id| docs.item(*id));
                found.into_iter().any(&mut read)
            })
        };

        if known || is_hidden(self) || declared.is_some() {
            let of_trait = found.iter().find(|id| is("trait", **id)).and_then(|id| self.origin(&there, *id).ok());

            if let (Some((docs, id)), Some(of)) = (of_trait, of) {
                self.derived.push((of.to_string(), Pending { name: rust.clone(), docs, id, span: span.clone() }));
            }

            return Ok(rust_path(&rust));
        }

        let has_any = !found.is_empty();
        let help =
            format!("some crates need a feature for it: `{krate} = {{ version = \"1\", features = [\"derive\"] }}`");
        let what = if has_any { "no derive called" } else { "no" };
        Err((format!("the Rust crate has {what} `{}`", path.join(".")), has_any.then_some(help)))
    }

    /// The item that `regex.Regex.new` starts with, and how many of the names
    /// it took.
    pub fn resolve(&mut self, path: &[&str], span: &Span) -> Result<(Found, usize), Problem> {
        self.span = span.clone();
        let krate = path[0];
        let mut docs = self.listed(krate)?;
        // Where the item is in `docs`, and how the program names it.
        let mut at = krate.to_string();
        let mut seen = at.clone();

        for (i, part) in path.iter().enumerate().skip(1) {
            let inside = at.clone();
            at = format!("{at}::{part}");
            seen = format!("{seen}.{part}");

            if docs.at(&at).is_empty() {
                (docs, at) = self.behind_star(&docs, &at).unwrap_or((docs, at));
            }

            let kind = |id: Id| docs.kind(id);
            let Some(id) = docs.first_at(&at) else {
                let near = docs.names_in(&inside).find(|n| n.eq_ignore_ascii_case(part));
                return Err((format!("the Rust crate has no `{seen}`"), near.map(|n| format!("did you mean `{n}`?"))));
            };
            let full = format!("Rust.{seen}");

            if let Some((_, own)) = OWN_TYPES.iter().find(|(t, _)| krate == "std" && t == part && kind(id) != "module")
            {
                return Err((
                    format!("`{full}` is `{own}` in Nozomi"),
                    Some(format!("use `{own}`: calls of Rust convert it")),
                ));
            }

            let refused = |what: &str| Err((format!("`{full}` is {what}, which can't be used yet"), None));

            let found = match kind(id) {
                "module" => {
                    (docs, at) = self.home(docs, id, at)?;
                    continue;
                }
                "function" => {
                    if !self.crates.fns.contains_key(&full) {
                        self.function(&docs, id, &full, &seen.replace('.', "::"))
                            .map_err(|why| (format!("`{full}` can't be used yet: {why}"), None))?;
                    }

                    Found::Function(full)
                }
                "struct" => {
                    let name = self.type_name(&docs, id).map_err(|why| (why, None))?;
                    self.constructor(&docs, id, &name);
                    Found::Struct(name)
                }
                "enum" => Found::Type(self.type_name(&docs, id).map_err(|why| (why, None))?),
                "trait" => {
                    self.add_trait(&docs, id, seen.replace('.', "::")).map_err(|why| (why, None))?;
                    Found::Type(full)
                }
                "macro" | "proc_macro" | "proc_attribute" | "proc_derive" => return refused("a macro"),
                "constant" | "static" => {
                    if !self.crates.fns.contains_key(&full) {
                        self.constant(&docs, id, &full, &seen.replace('.', "::"))
                            .map_err(|why| (format!("`{full}` can't be used yet: {why}"), None))?;
                    }

                    Found::Function(full)
                }
                "type_alias" => {
                    let known = self.alias(&docs, id);

                    match known.map_err(|why| (format!("`{full}` can't be used yet: {why}"), None))? {
                        RustTy::Named(name, args) if args.iter().all(|a| matches!(a, RustTy::Param(_))) => {
                            if self.crates.types[&name].is_struct {
                                Found::Struct(name)
                            } else {
                                Found::Type(name)
                            }
                        }
                        t => Found::Alias(full, self.alias_params(&docs, id), written_type(&t)),
                    }
                }
                other => return refused(&format!("a {other}")),
            };

            if let Found::Struct(name) | Found::Type(name) = &found {
                self.named.insert(name.clone());
            }

            return Ok((found, i + 1));
        }

        Err((format!("`{seen}` is a whole module"), Some(format!("name something in it, as in `use Rust.{seen}.…`"))))
    }

    /// Where the names in a module are: `std::rc` is one of `alloc`, which may
    /// keep it in a private one.
    fn home(&mut self, docs: Rc<Docs>, module: Id, at: String) -> Result<(Rc<Docs>, String), Problem> {
        let Some(path) = docs.declared(module).filter(|d| !d.own).map(|d| d.path.clone()) else {
            return Ok((docs, at));
        };
        let docs = self.docs(&path[0]).map_err(|e| (e, None))?;
        let public = docs.find(&path).and_then(|id| docs.public(id));
        let at = public.map_or(path.join("::"), String::from);
        Ok((docs, at))
    }

    /// The methods of this trait work from now on.
    fn add_trait(&mut self, docs: &Rc<Docs>, id: Id, name: String) -> Result<(), String> {
        let (docs, id) = self.origin(docs, id)?;

        if !self.traits.iter().any(|t| t.id == id && t.docs.name == docs.name) {
            self.traits.push(Pending { name, docs, id, span: self.span.clone() });
        }

        Ok(())
    }

    /// The module of `use Rust.rayon.prelude.*`, whose traits are all used then.
    pub fn module(&mut self, path: &[String], span: &Span) -> Result<RustModule, Problem> {
        self.span = span.clone();
        let mut docs = self.listed(&path[0])?;
        let mut at = path[0].clone();

        for (i, part) in path.iter().enumerate().skip(1) {
            at = format!("{at}::{part}");

            if docs.at(&at).is_empty() {
                (docs, at) = self.behind_star(&docs, &at).unwrap_or((docs, at));
            }

            let seen = path[..=i].join(".");
            let id = docs.first_at(&at).ok_or_else(|| (format!("the Rust crate has no `{seen}`"), None))?;

            if docs.kind(id) != "module" {
                let message = format!("`Rust.{seen}` isn't a module, so `*` has nothing to take");
                return Err((message, Some(format!("use it by its name: `use Rust.{seen}`"))));
            }

            (docs, at) = self.home(docs, id, at)?;
        }

        self.add_traits(&docs, &at, &path.join("::"), &mut HashSet::new());
        Ok(RustModule { path: path.to_vec(), docs, at })
    }

    /// The traits at `at` in `docs`, which the program sees in `seen`.
    fn add_traits(&mut self, docs: &Rc<Docs>, at: &str, seen: &str, done: &mut HashSet<String>) {
        if !done.insert(at.to_string()) {
            return;
        }

        let mut names: Vec<String> = docs.names_in(at).map(String::from).collect();
        names.sort();

        for name in names {
            for &id in docs.at(&format!("{at}::{name}")) {
                if docs.kind(id) == "trait" {
                    // One that can't be used is as good as none.
                    let _ = self.add_trait(docs, id, format!("{seen}::{name}"));
                }
            }
        }

        for (_, other) in docs.whole.iter().filter(|(path, _)| path == at) {
            if let Ok(docs) = self.docs(other.split("::").next().unwrap_or_default()) {
                self.add_traits(&docs, other, seen, done);
            }
        }
    }

    /// Does the module have something of this name that a program can use?
    pub fn has(&mut self, module: &RustModule, name: &str) -> bool {
        let at = format!("{}::{name}", module.at);
        let is_item = |docs: &Docs, at: &str| {
            docs.first_at(at).is_some_and(|id| {
                !matches!(docs.kind(id), "module" | "macro" | "proc_macro" | "proc_attribute" | "proc_derive")
            })
        };

        is_item(&module.docs, &at) || self.behind_star(&module.docs, &at).is_some_and(|(docs, at)| is_item(&docs, &at))
    }

    fn docs(&mut self, name: &str) -> Result<Rc<Docs>, String> {
        if let Some(d) = self.docs.get(name) {
            return Ok(d.clone());
        }

        let text = match &self.package {
            _ if STD.contains(&name) => std_docs(name)?,
            Some(package) => package.docs(name)?,
            None => return Err(format!("there is no crate `{name}`")),
        };

        let docs = Docs::read(name, &text).ok_or_else(super::docs::unknown_format)?;

        if let Some(format) = docs.newer_format {
            let known = "Nozomi doesn't know this version of `rustdoc` yet";
            self.newer_docs =
                Some(format!("{known} (its JSON has format {format}), which may be why: try an older Rust"));
        }

        let docs = Rc::new(docs);
        self.docs.insert(name.to_string(), docs.clone());
        Ok(docs)
    }

    /// The declarations, once the whole program is known. `members` holds
    /// every `.name` in it, and `own` the methods it has itself: `User.parse`.
    pub fn finish(mut self, members: &HashSet<String>, own: &HashSet<String>) -> Imported {
        for (of, p) in std::mem::take(&mut self.derived) {
            self.span = p.span.clone();
            self.derived_methods(&of, &p, members, own);
        }

        let traits = std::mem::take(&mut self.traits);

        for t in &traits {
            self.span = t.span.clone();
            self.trait_methods(t, members);
        }

        self.traits = traits;

        while !self.queue.is_empty() {
            while let Some(p) = self.queue.pop() {
                self.span = p.span.clone();
                self.define(&p, members);
            }

            // What an operator returns may be one more type.
            self.operators(members);
        }

        let unnamed = self.crates.types.keys().filter(|n| !self.named.contains(*n)).cloned().collect();
        Imported {
            items: self.items,
            refused: self.refused,
            unnamed,
            shapes: self.shapes,
            asked: self.asked,
            crates: self.crates,
        }
    }

    // ------------------------------------------------------------- types

    /// The Nozomi name of a type of a crate: `Rust.regex.Match`.
    fn type_name(&mut self, docs: &Rc<Docs>, id: Id) -> Result<String, Refused> {
        let declared = docs.declared(id).ok_or("rustdoc doesn't describe one of its types")?;

        if let Some(n) = self.names.get(&declared.path) {
            return Ok(n.clone());
        }

        let short = declared.path.last().cloned().unwrap_or_default();

        if !matches!(declared.kind.as_str(), "struct" | "enum") {
            return Err(format!("`{short}` is a {}", declared.kind));
        }

        // Another crate's type, seen through this one.
        let origin = if declared.own { docs.clone() } else { self.docs(&declared.path[0])? };
        let own_id = if declared.own { Some(id) } else { origin.find(&declared.path) };
        let own_id = own_id.ok_or_else(|| format!("`{short}` is private"))?;
        let is_std = STD.contains(&origin.name.as_str());

        let public = if is_std {
            // `alloc::rc::Rc` is `std::rc::Rc`.
            origin
                .public(own_id)
                .and_then(|p| p.split_once("::"))
                .map(|p| format!("std::{}", p.1))
                .or_else(|| self.docs.get("std")?.reexport(&declared.path).map(String::from))
        } else {
            let listed = self.lists(&origin.name) || self.seen_in.contains_key(&origin.name);
            let public = docs.public(id).or_else(|| origin.public(own_id).filter(|_| listed));
            public.map(|p| self.as_seen(p.to_string()))
        };

        let Some(public) = public else {
            return Err(format!(
                "the type `{short}` can't be named: it is private, or in a crate that `[rust]` doesn't list"
            ));
        };
        let name = format!("Rust.{}", public.replace("::", "."));
        self.names.insert(declared.path.clone(), name.clone());
        let ty = RustType {
            path: rust_path(&public),
            object: None,
            numbers: vec![],
            lifetimes: 0,
            is_struct: declared.kind == "struct",
            clone: false,
            copy_if: vec![],
            clone_if: vec![],
            send: OnThreads::default(),
            sync: OnThreads::default(),
            display: false,
            debug: false,
            fields: HashMap::new(),
            partial: HashSet::new(),
        };
        self.crates.types.insert(name.clone(), ty);
        self.homes.insert(name.clone(), (origin.clone(), own_id));
        self.queue.push(Pending { name: name.clone(), docs: origin, id: own_id, span: self.span.clone() });
        Ok(name)
    }

    fn ty(&mut self, t: &Json, scope: &Scope) -> Result<RustTy, Refused> {
        let (kind, data) = t.only().ok_or("a type is unknown")?;
        let part = |key: &str| data.get(key).ok_or("a type is unknown");
        Ok(match kind {
            "primitive" => match data.str().unwrap_or("") {
                "str" => RustTy::Text(Text::Str),
                "never" => return Err("it never returns".into()),
                p @ ("f16" | "f128") => return Err(format!("Nozomi has no `{p}`")),
                p => RustTy::Prim(p.into()),
            },
            "generic" => match data.str().unwrap_or("") {
                "Self" => scope.self_ty.clone().ok_or("its `Self` is unknown")?,
                p => scope.types.get(p).cloned().unwrap_or_else(|| RustTy::Param(p.into())),
            },
            "tuple" if data.items().is_empty() => RustTy::Unit,
            "tuple" => RustTy::Tuple(data.items().iter().map(|t| self.ty(t, scope)).collect::<Result<_, _>>()?),
            "slice" => RustTy::Slice(self.ty(data, scope)?.boxed()),
            "array" => {
                let len = match part("len")?.str().unwrap_or("") {
                    len if len.parse::<usize>().is_ok() => len,
                    len => match scope.types.get(len) {
                        Some(RustTy::Param(len) | RustTy::Number(len)) => len,
                        None if is_name(len) => len,
                        _ => return Err("it has an array whose length is worked out".into()),
                    },
                };

                RustTy::Array(self.ty(part("type")?, scope)?.boxed(), len.to_string())
            }
            "borrowed_ref" => {
                let mutable = part("is_mutable")?.is_true();
                let to = part("type")?;

                let inside = match (self.ty(to, scope), to.get("dyn_trait")) {
                    (Err(_), Some(object)) => {
                        let traits = object.get("traits").map(|t| t.items()).unwrap_or_default();
                        self.object(&traits.iter().collect::<Vec<_>>(), Held::Behind, scope)?
                    }
                    (t, _) => t?,
                };

                RustTy::Ref(mutable, inside.boxed())
            }
            "impl_trait" => {
                let bounds: Vec<&Json> = data.items().iter().collect();

                match self.from_bounds(&bounds, scope)? {
                    Some(t) => t,
                    None if scope.is_result => {
                        let lent = bounds.iter().any(|b| b.get("outlives").is_some_and(|l| l.str() != Some("'static")));
                        RustTy::Impl(self.object(&bounds, Held::Boxed { lent }, scope)?.boxed())
                    }
                    None => return Err("it uses an `impl Trait` that Nozomi has no type for".into()),
                }
            }
            "dyn_trait" => {
                let traits = part("traits")?.items();
                let named = |n: &str| {
                    traits.iter().any(|t| t.get("trait").and_then(|t| t.get("path")).and_then(Json::str) == Some(n))
                };
                // `Any` is what a thread that stopped leaves behind.
                let errors = ["Error", "std::error::Error", "core::error::Error", "error::Error", "Any"];

                if errors.iter().any(|n| named(n)) {
                    return Ok(RustTy::Error);
                }

                match self.from_bounds(&traits.iter().collect::<Vec<_>>(), scope)? {
                    Some(t @ RustTy::Fn(..)) => t,
                    _ => return Err("it uses a `dyn Trait`".into()),
                }
            }
            "qualified_path" => {
                let of_self = part("self_type")?.get("generic").and_then(Json::str) == Some("Self");
                let name = part("name")?.str().unwrap_or("");

                match scope.associated.get(name).filter(|_| of_self) {
                    Some(t) => t.clone(),
                    None => match self.ty(part("self_type")?, scope) {
                        Ok(RustTy::Iter(t)) if name == "Item" => *t,
                        Ok(of) => {
                            let found = self.associated(data, of, name, scope)?;
                            found.ok_or_else(|| format!("it uses the associated type `{name}`"))?
                        }
                        Err(why) => return Err(why),
                    },
                }
            }
            "resolved_path" => self.named(data, scope)?,
            "raw_pointer" => return Err("it uses a raw pointer".into()),
            "function_pointer" => {
                let sig = part("sig")?;
                let inputs = sig.get("inputs").map(|i| i.items()).unwrap_or_default();
                let inputs = inputs.iter().filter_map(|i| i.items().get(1));
                let ps = inputs.map(|t| self.ty(t, scope)).collect::<Result<_, _>>()?;
                let ret = sig.has("output").map_or(Ok(RustTy::Unit), |t| self.ty(t, scope))?;
                RustTy::Fn(ps, ret.boxed(), false)
            }
            other => return Err(format!("it uses a type Nozomi doesn't have ({other})")),
        })
    }

    /// `<of as Trait>::Name`, for a trait of a crate.
    fn associated(&mut self, path: &Json, of: RustTy, name: &str, scope: &Scope) -> Result<Option<RustTy>, Refused> {
        let Some(tr) = path.has("trait") else { return Ok(None) };
        let (docs, id) = self.origin(&scope.docs, tr.get("id").and_then(id).ok_or("a trait is unknown")?)?;
        let declared = docs.declared(id).ok_or("a trait is unknown")?;

        if STD.contains(&docs.name.as_str()) {
            if name == "IntoIter"
                && declared.path.last().is_some_and(|s| s == "IntoIterator")
                && matches!(of, RustTy::Iter(_))
            {
                return Ok(Some(of));
            }

            return Ok(None);
        }

        let family = format!("Rust.<{}>.{name}", declared.path.join("."));
        let about = docs.item(id).map(|i| inner(i).1).ok_or("a trait is unknown")?;
        let given = self.args(tr, scope)?;
        let mut args = vec![of.clone()];
        args.extend(self.with_defaults(&docs, about, given, Some(of))?.0);
        args.extend(self.args(path, scope)?);

        if !self.crates.families.contains_key(&family) {
            // The types in it can have it themselves.
            self.crates.families.insert(family.clone(), vec![]);
            let impls = ids(about.get("implementations")).into_iter().filter_map(|id| docs.item(id));
            let impls = impls.map(|i| inner(i).1).filter(|i| !i.get("is_negative").is_some_and(Json::is_true));
            let mut all: Vec<RustFamily> = impls.filter_map(|i| self.family(&docs, about, i, name).ok()).collect();
            // `impl<T> Shape for T` comes after those for one type.
            all.sort_by_key(|f| matches!(f.args[0], RustTy::Param(_)));
            self.crates.families.insert(family.clone(), all);
        }

        Ok(Some(RustTy::Assoc(family, args)))
    }
    /// What an impl says that its type `wanted` is.
    fn family(&mut self, docs: &Rc<Docs>, tr: &Json, imp: &Json, wanted: &str) -> Result<RustFamily, Refused> {
        let mut params: Vec<String> = bounds_of(imp).into_iter().map(|b| b.0).collect();
        let mut scope = Scope {
            docs: docs.clone(),
            self_ty: None,
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let of = self.ty(imp.get("for").ok_or("a type is unknown")?, &scope)?;
        scope.self_ty = Some(of.clone());
        let given = self.args(imp.get("trait").ok_or("a trait is unknown")?, &scope)?;
        let mut args = vec![of.clone()];
        args.extend(self.with_defaults(docs, tr, given, Some(of))?.0);

        for item in ids(imp.get("items")).into_iter().filter_map(|id| docs.item(id)) {
            let ("assoc_type", about) = inner(item) else { continue };
            let is = self.ty(about.get("type").ok_or("a type is unknown")?, &scope);

            if name(item) != wanted {
                scope.associated.extend(is.ok().map(|t| (name(item).to_string(), t)));
                continue;
            }

            // `type Buffer<T> = …` has parameters of its own.
            for (own, _) in type_params(about) {
                args.push(RustTy::Param(own.clone()));
                params.push(own);
            }

            return Ok(RustFamily { params, args, is: is? });
        }

        Err("it doesn't say".into())
    }

    /// The types between a path's `<` and `>`.
    fn args(&mut self, path: &Json, scope: &Scope) -> Result<Vec<RustTy>, Refused> {
        self.args_in(path.has("args"), scope)
    }
    fn args_in(&mut self, args: Option<&Json>, scope: &Scope) -> Result<Vec<RustTy>, Refused> {
        let args = args.and_then(|a| a.get("angle_bracketed")).and_then(|a| a.get("args"));
        let mut out = Vec::new();

        for a in args.map(|a| a.items()).unwrap_or_default() {
            match a.only() {
                Some(("type", t)) => out.push(self.ty(t, scope)?),
                Some(("const", n)) => {
                    let text = n.get("expr").and_then(Json::str).unwrap_or("");
                    let is_known = text.parse::<u128>().is_ok();
                    out.push(match scope.types.get(text) {
                        _ if is_known => RustTy::Number(text.into()),
                        Some(t) => t.clone(),
                        None if is_name(text) => RustTy::Param(text.into()),
                        None => return Err(format!("it has `{text}` as a type parameter")),
                    });
                }
                _ => {}
            }
        }

        Ok(out)
    }

    fn named(&mut self, path: &Json, scope: &Scope) -> Result<RustTy, Refused> {
        let id = path.get("id").and_then(id).ok_or("a type is unknown")?;
        let declared = scope.docs.declared(id).ok_or("rustdoc doesn't describe one of its types")?;
        let short = declared.path.last().map(|s| s.as_str()).unwrap_or("");

        if let Some(inside) = dyn_inside(path).filter(|_| short == "Box") {
            let traits = inside.get("traits").map(|t| t.items()).unwrap_or_default();
            let traits: Vec<&Json> = traits.iter().collect();

            match self.from_bounds(&traits, scope)? {
                // A box with an iterator is an iterator.
                Some(t @ RustTy::Iter(_)) if scope.is_result => return Ok(t),
                Some(t @ RustTy::Iter(_)) => return Ok(RustTy::Box(t.boxed())),
                Some(_) => {}
                None if traits
                    .iter()
                    .filter_map(|t| bound(t))
                    .any(|t| ["Error", "Any"].contains(&t.trait_.as_str())) => {}
                None => {
                    let lent = inside.has("lifetime").is_some_and(|l| l.str() != Some("'static"));
                    return self.object(&traits, Held::Boxed { lent }, scope);
                }
            }
        }

        if STD.contains(&declared.path[0].as_str()) {
            let mut args = self.args(path, scope)?.into_iter();
            let mut next = || args.next().ok_or("a type is unknown").map(RustTy::boxed);

            let known = match short {
                "String" => RustTy::Text(Text::String),
                "Path" => RustTy::Text(Text::Path),
                "PathBuf" => RustTy::Text(Text::PathBuf),
                "OsStr" => RustTy::Text(Text::OsStr),
                "OsString" => RustTy::Text(Text::OsString),
                "Vec" => RustTy::Vec(next()?),
                "Option" => RustTy::Option(next()?),
                "Range" if declared.path[1] == "ops" => RustTy::Range(next()?),
                "Result" if declared.path[1] == "result" => RustTy::Result(next()?, next()?),
                "Box" => match *next()? {
                    RustTy::Error => RustTy::Error,
                    RustTy::Text(_) | RustTy::Slice(_) => return Err("it uses a boxed slice".into()),
                    // `Box<dyn FnMut()>` is `Box<dyn FnMut() + 'static>`.
                    RustTy::Fn(ps, r, changes) => {
                        let is_lent = dyn_inside(path)
                            .and_then(|d| d.has("lifetime"))
                            .is_some_and(|l| l.str() != Some("'static"));
                        RustTy::Box(RustTy::Fn(ps, r, changes && (scope.is_result || is_lent)).boxed())
                    }
                    t => RustTy::Box(t.boxed()),
                },
                "Cow" => match *next()? {
                    RustTy::Text(Text::Str) => RustTy::Text(Text::Cow),
                    _ => return Err("it uses a `Cow` of something other than text".into()),
                },
                "HashMap" => RustTy::Map(next()?, next()?),
                n if n.ends_with("Error") => RustTy::Error,
                _ => RustTy::Unit,
            };

            if known != RustTy::Unit {
                return Ok(known);
            }
        }

        if declared.kind == "type_alias" {
            let args = self.args(path, scope)?;
            let origin = if declared.own { scope.docs.clone() } else { self.docs(&declared.path[0])? };
            let own_id = if declared.own { Some(id) } else { origin.find(&declared.path) };
            let item = own_id.and_then(|id| origin.item(id)).ok_or_else(|| format!("`{short}` is private"))?;
            let (_, alias) = inner(item);
            return self.meaning(&origin, alias, args);
        }

        let name = self.type_name(&scope.docs, id)?;
        let mut args = self.args(path, scope)?;

        // Another crate's type, or one of this crate.
        let origin = if declared.own { scope.docs.clone() } else { self.docs(&declared.path[0])? };
        let own_id = if declared.own { Some(id) } else { origin.find(&declared.path) };

        if let Some(item) = own_id.and_then(|id| origin.item(id)) {
            let about = inner(item).1;
            let params = type_params(about);
            let needed = params.iter().rposition(|p| !p.1).map_or(0, |i| i + 1);

            if args.len() < needed {
                args = self.with_defaults(&origin, about, args, None)?.0;
            }

            // Nozomi leaves out a parameter that keeps its default.
            for (i, (param, _)) in params.iter().enumerate().filter(|(i, p)| p.1 && *i < args.len()) {
                let default = self.with_defaults(&origin, about, args[..i].to_vec(), None).map(|d| d.0[i].clone());

                match (&args[i], default) {
                    (RustTy::Param(p), Ok(default)) => drop(self.usual.insert(p.clone(), default)),
                    (RustTy::Param(_), _) => {}
                    (t, Ok(default)) if *t == default => {}
                    _ => return Err(format!("it needs a `{short}` with another `{param}` than the usual one")),
                }
            }

            let mut params = params.iter();
            args.retain(|_| params.next().is_none_or(|p| !p.1));
        }

        Ok(RustTy::Named(name, args))
    }

    /// The type of a value of which only these traits are known.
    fn object(&mut self, bounds: &[&Json], held: Held, scope: &Scope) -> Result<RustTy, Refused> {
        let mut traits: Vec<Bounded> = bounds.iter().filter_map(|b| bound(b)).collect();
        let is_auto = |b: &Bounded| AUTO.contains(&b.trait_.as_str());
        traits.sort_by_key(|b| is_auto(b));
        let Some(main) = traits.first().filter(|b| !is_auto(b)) else {
            return Err("it returns a value that Rust says nothing about".into());
        };
        let short = &main.trait_;
        // `dyn Handler<u32, Out = String>`: both are in the brackets.
        let mut args = self.args_in(main.args, scope)?;
        let mut names = Vec::new();
        let constraints = main.args.and_then(|a| a.get("angle_bracketed")).and_then(|a| a.get("constraints"));

        for c in constraints.map(|c| c.items()).unwrap_or_default() {
            let is = c.get("binding").and_then(|b| b.get("equality")).and_then(|t| t.get("type"));
            args.push(self.ty(is.ok_or("a type is unknown")?, scope)?);
            names.push(name(c).to_string());
        }

        let id = main.id.ok_or("a trait is unknown")?;
        let public = self.trait_path(&scope.docs, id).ok_or_else(|| format!("its trait `{short}` can't be named"))?;
        let (origin, own_id) = self.origin(&scope.docs, id)?;
        let about = origin.item(own_id).map(|i| inner(i).1).ok_or("rustdoc doesn't describe one of its traits")?;

        if about.get("is_dyn_compatible").is_some_and(|b| !b.is_true()) {
            return Err(format!("a value with the trait `{short}` can't be in a box"));
        }

        let mut generics: Vec<String> = type_params(about).into_iter().map(|p| p.0).collect();

        if generics.len() + names.len() != args.len() {
            return Err(format!("a type in the brackets of its `dyn {short}` is left out"));
        }

        let holes: Vec<String> = (0..args.len()).map(|i| format!("{{{i}}}")).collect();
        let bound = names.iter().zip(&holes[generics.len()..]).map(|(n, hole)| format!("{n} = {hole}"));
        let inside: Vec<String> = holes[..generics.len()].iter().cloned().chain(bound).collect();
        let inside = if inside.is_empty() { String::new() } else { format!("<{}>", inside.join(", ")) };
        generics.extend(names);
        let mut autos: Vec<&str> = traits[1..].iter().filter(|b| is_auto(b)).map(|b| b.trait_.as_str()).collect();
        autos.sort_unstable();
        let lent = matches!(held, Held::Boxed { lent: true });
        let more = autos.iter().map(|a| format!(" + {a}")).chain(lent.then(|| " + '_".to_string())).collect::<String>();
        let (home, short) = public.rsplit_once("::").ok_or("a trait is unknown")?;
        let kind = if matches!(held, Held::Behind) { UNBOXED } else { "" };
        let name = format!("Rust.{}{OBJECT}{short}{more}{kind}", home.replace("::", "."));

        if !self.crates.types.contains_key(&name) {
            let autos = autos.iter().map(|a| format!(" + ::std::marker::{a}")).collect::<String>();
            let object = format!("dyn {}{inside}{autos}{}", rust_path(&public), if lent { " + '_" } else { "" });
            let ty = RustType {
                path: if kind.is_empty() { format!("Box<{object}>") } else { format!("({object})") },
                object: Some(object),
                numbers: vec![],
                lifetimes: lent as usize,
                is_struct: true,
                clone: false,
                copy_if: vec![],
                clone_if: vec![],
                send: OnThreads::default(),
                sync: OnThreads::default(),
                display: false,
                debug: false,
                fields: HashMap::new(),
                partial: HashSet::from([String::new()]),
            };
            self.crates.types.insert(name.clone(), ty);
            self.objects.insert(name.clone(), generics);
            self.queue.push(Pending { name: name.clone(), docs: origin, id: own_id, span: self.span.clone() });
        }

        Ok(RustTy::Named(name, args))
    }

    /// What a box with a trait's value can do: the methods of the trait, and of
    /// the ones it needs.
    fn define_object(&mut self, p: &Pending, members: &HashSet<String>) {
        let generics = self.objects[&p.name].clone();
        let params: Vec<RustTy> = generics.iter().map(|g| RustTy::Param(g.clone())).collect();
        let self_ty = RustTy::Named(p.name.clone(), params.clone());
        let known: HashMap<String, RustTy> = generics.iter().cloned().zip(params.iter().cloned()).collect();
        let (mut left, mut seen) = (vec![(p.docs.clone(), p.id, params)], HashSet::new());
        let (mut fns, mut display) = (Vec::new(), false);

        while let Some((docs, id, args)) = left.pop() {
            let Some(item) = docs.item(id).filter(|_| seen.insert((docs.name.clone(), id))) else { continue };
            let is_std = STD.contains(&docs.name.as_str());
            display |= is_std && name(item) == "Display";
            let about = inner(item).1;
            let names: Vec<String> = type_params(about).into_iter().map(|p| p.0).collect();
            let args = args[..names.len().min(args.len())].to_vec();
            let scope = Scope {
                docs: docs.clone(),
                self_ty: Some(self_ty.clone()),
                types: names.into_iter().zip(args.iter().cloned()).collect(),
                associated: known.clone(),
                is_result: false,
                lifetimes: vec![],
            };

            for b in about.get("bounds").map(|b| b.items()).unwrap_or_default().iter().filter_map(bound) {
                let of = b.id.and_then(|id| self.origin(&docs, id).ok()).zip(self.args_in(b.args, &scope).ok());
                left.extend(of.map(|((docs, id), args)| (docs, id, args)));
            }

            let Some(path) = self.trait_path(&docs, id).filter(|_| !is_std || !OWN_WAY.contains(&name(item))) else {
                continue;
            };

            for item in ids(about.get("items")).into_iter().filter_map(|id| docs.item(id)) {
                let n = name(item).to_string();
                let full = format!("{}.{n}", p.name);

                if inner(item).0 != "function" || !members.contains(&n) || self.crates.fns.contains_key(&full) {
                    continue;
                }

                let path = Path::Method(self_ty.clone(), Some((rust_path(&path), args.clone())), n.clone());

                match self.signature(item, &n, path, &scope) {
                    Ok((def, f)) if def.generics.is_empty() && matches!(f.params.first(), Some(RustTy::Ref(..))) => {
                        self.crates.fns.insert(full, vec![f]);
                        fns.push(def);
                    }
                    Ok(_) => drop(self.refused.insert(full, "a value in a box doesn't have it".into())),
                    Err(why) => drop(self.refused.insert(full, why)),
                }
            }
        }

        if let Some(t) = self.crates.types.get_mut(&p.name) {
            t.display = display;
        }

        let span = self.span.clone();
        self.items.push(Stmt::Struct(StructDef {
            name: p.name.clone(),
            generics: generics.clone(),
            fields: vec![],
            deriving: if display { vec!["Display".into()] } else { vec![] },
            attributes: vec![],
            is_distinct: false,
            span: span.clone(),
        }));
        let ty = written_type(&self_ty);
        let items = vec![Stmt::Fns { rec: false, fns }];
        let bounds =
            generics.into_iter().map(|param| Bound { param, traits: vec![], places: vec![], items: vec![] }).collect();
        self.items.push(Stmt::Impl(ImplDef { trait_name: None, ty, bounds, items, span }));
    }

    /// The path a program names a trait by, if it can.
    /// What a derive gives a type: the functions of its trait, and of the ones that
    /// needs.
    fn derived_methods(&mut self, of: &str, p: &Pending, members: &HashSet<String>, own: &HashSet<String>) {
        let self_ty = RustTy::Twin(Ty::Named(of.to_string(), vec![]));
        let mut scope = Scope {
            docs: p.docs.clone(),
            self_ty: Some(self_ty.clone()),
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let mut fns = Vec::new();
        let (mut left, mut seen) = (vec![(p.docs.clone(), p.id)], HashSet::new());

        while let Some((docs, id)) = left.pop() {
            let is_std = STD.contains(&docs.name.as_str());
            let is_new = !is_std && seen.insert((docs.name.clone(), id));
            let Some(about) = docs.item(id).map(|i| inner(i).1).filter(|_| is_new) else { continue };

            for b in about.get("bounds").map(|b| b.items()).unwrap_or_default().iter().filter_map(bound) {
                left.extend(b.id.and_then(|id| self.origin(&docs, id).ok()));
            }

            let path = if id == p.id { Some(p.name.clone()) } else { self.trait_path(&docs, id) };
            let Some(path) = path.filter(|_| type_params(about).is_empty()) else { continue };
            scope.docs = docs.clone();

            for item in ids(about.get("items")).into_iter().filter_map(|id| docs.item(id)) {
                let n = name(item).to_string();
                let full = format!("{of}.{n}");
                let is_known = own.contains(&full) || self.crates.fns.contains_key(&full);

                if inner(item).0 != "function" || !members.contains(&n) || is_known {
                    continue;
                }

                let path = Path::Method(self_ty.clone(), Some((rust_path(&path), vec![])), n.clone());

                match self.signature(item, &n, path, &scope) {
                    Ok((def, f)) => {
                        self.crates.fns.insert(full, vec![f]);
                        fns.push(def);
                    }
                    Err(why) => drop(self.refused.insert(full, why)),
                }
            }
        }

        if !fns.is_empty() {
            self.items.push(Stmt::Impl(ImplDef {
                trait_name: None,
                ty: written_type(&self_ty),
                bounds: vec![],
                items: vec![Stmt::Fns { rec: false, fns }],
                span: self.span.clone(),
            }));
        }
    }

    fn trait_path(&mut self, docs: &Rc<Docs>, id: Id) -> Option<String> {
        let declared = docs.declared(id)?;

        if STD.contains(&declared.path[0].as_str()) {
            // `core::str::traits::FromStr` is `std::str::FromStr`.
            return Some(format!("std::{}::{}", declared.path[1], declared.path.last()?));
        }

        docs.public(id).map(String::from).or_else(|| self.public_elsewhere(&declared.path)).map(|p| self.as_seen(p))
    }

    /// The type that a list of bounds comes down to: a function, a list, text
    /// or a range. `None` when any type with those traits will do.
    fn from_bounds(&mut self, bounds: &[&Json], scope: &Scope) -> Result<Option<RustTy>, Refused> {
        for b in bounds.iter().filter_map(|b| bound(b)) {
            let brackets = b.args.and_then(|a| a.get("angle_bracketed"));
            let first = |s: &mut Self| -> Option<RustTy> {
                let t = brackets?.get("args")?.items().iter().find_map(|a| a.get("type"))?;
                s.ty(t, scope).ok()
            };

            match b.trait_.as_str() {
                "Fn" | "FnMut" | "FnOnce" => {
                    let Some(shape) = b.args.and_then(|a| a.get("parenthesized")) else { continue };
                    let inputs = shape.get("inputs").map(|i| i.items()).unwrap_or_default();
                    let ps = inputs.iter().map(|t| self.ty(t, scope)).collect::<Result<_, _>>()?;

                    let ret = match shape.has("output") {
                        Some(t) => self.ty(t, scope)?,
                        None => RustTy::Unit,
                    };

                    // One that lasts forever can't borrow a variable to change it.
                    let is_kept = !scope.is_result && is_static(bounds);
                    return Ok(Some(RustTy::Fn(ps, ret.boxed(), b.trait_ != "Fn" && !is_kept)));
                }
                "IntoIterator" | "Iterator" | "DoubleEndedIterator" | "ExactSizeIterator" => {
                    let constraints =
                        brackets.and_then(|a| a.get("constraints")).map(|c| c.items()).unwrap_or_default();
                    let item = constraints
                        .iter()
                        .find(|c| c.get("name").and_then(Json::str) == Some("Item"))
                        .and_then(|c| c.get("binding")?.get("equality")?.get("type"));
                    if let Some(item) = item {
                        return Ok(Some(RustTy::Iter(self.ty(item, scope)?.boxed())));
                    }
                }
                "AsRef" => {
                    if let Some(RustTy::Text(_)) = first(self) {
                        return Ok(Some(RustTy::Ref(false, RustTy::Text(Text::Str).boxed())));
                    }
                }
                "Into" => {
                    if let Some(RustTy::Text(_)) = first(self) {
                        return Ok(Some(RustTy::Text(Text::String)));
                    }
                }
                name => {
                    // Rust's own `RangeBounds` is there for a pair of ends too.
                    if name == "RangeBounds" || b.id.is_some_and(|id| only_ranges(&scope.docs, id)) {
                        if let Some(t) = first(self) {
                            return Ok(Some(RustTy::AnyRange(t.boxed())));
                        }
                    }
                }
            }
        }

        Ok(None)
    }

    // ------------------------------------------------------------- functions

    fn function(&mut self, docs: &Rc<Docs>, id: Id, full: &str, path: &str) -> Result<(), Refused> {
        let (origin, id) = self.origin(docs, id)?;
        let item = origin.item(id).ok_or("rustdoc doesn't describe it")?;
        let scope = Scope {
            docs: origin.clone(),
            self_ty: None,
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let (def, f) = self.signature(item, full, Path::Free(rust_path(&path)), &scope)?;
        self.crates.fns.insert(full.into(), vec![f]);
        self.items.push(Stmt::Fns { rec: false, fns: vec![def] });
        Ok(())
    }

    /// The crate an item is from: others can show it too.
    fn origin(&mut self, docs: &Rc<Docs>, id: Id) -> Result<(Rc<Docs>, Id), Refused> {
        let declared = docs.declared(id).ok_or("rustdoc doesn't describe it")?;

        if declared.own {
            return Ok((docs.clone(), id));
        }

        let origin = self.docs(&declared.path[0])?;
        let own_id = origin.find(&declared.path).ok_or("rustdoc doesn't describe it")?;
        Ok((origin, own_id))
    }

    fn constant(&mut self, docs: &Rc<Docs>, id: Id, full: &str, path: &str) -> Result<(), Refused> {
        let (docs, id) = self.origin(docs, id)?;
        let (kind, data) = inner(docs.item(id).ok_or("rustdoc doesn't describe it")?);

        if data.get("is_mutable").is_some_and(Json::is_true) {
            return Err("any thread may change it".into());
        }

        let scope = Scope {
            docs: docs.clone(),
            self_ty: None,
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let mut t = self.ty(data.get("type").ok_or("a type is unknown")?, &scope)?;
        let mut path = rust_path(&path);

        if kind == "static" && !t.holds_borrow() {
            // Everyone shares it.
            t = RustTy::Ref(false, t.boxed());
            path = format!("&{path}");
        }

        let (def, f) = self.value(full, Path::Free(path), t);
        self.crates.fns.insert(full.into(), vec![f]);
        self.items.push(Stmt::Fns { rec: false, fns: vec![def] });
        Ok(())
    }

    /// A constant is a function without parameters to the checker.
    fn value(&self, name: &str, path: Path, ret: RustTy) -> (FnDef, RustFn) {
        let def = self.declaration(name, &[], &ret);
        (
            def,
            RustFn {
                path,
                params: vec![],
                ret,
                generics: vec![],
                is_unsafe: false,
                is_value: true,
                lends: vec![],
                keeps: vec![],
                to_threads: vec![],
            },
        )
    }

    fn declaration(&self, name: &str, params: &[RustTy], ret: &RustTy) -> FnDef {
        FnDef {
            is_unsafe: false,
            is_async: false,
            name: name.into(),
            generics: vec![],
            receiver: None,
            unit_param: params.is_empty(),
            params: params.iter().enumerate().map(|(i, t)| self.param(format!("x{i}"), t)).collect(),
            ret: Some(written_type(ret)),
            body: no_body(),
            span: self.span.clone(),
            bounds: vec![],
            listed_self: None,
            is_ignorable: false,
            docs: vec![],
        }
    }

    /// `struct Meters(pub f64)` has a function `Meters`.
    fn constructor(&mut self, docs: &Rc<Docs>, id: Id, name: &str) {
        if self.crates.fns.contains_key(name) {
            return;
        }

        let Ok((docs, id)) = self.origin(docs, id) else { return };
        let Some(item) = docs.item(id).filter(|i| !is_non_exhaustive(i)) else { return };
        let data = inner(item).1;
        let generics: Vec<String> = type_params(data).into_iter().filter(|g| !g.1).map(|g| g.0).collect();
        let types: HashMap<_, _> = generics.iter().map(|g| (g.clone(), RustTy::Param(g.clone()))).collect();
        let ret = RustTy::Named(name.into(), generics.iter().map(|g| types[g].clone()).collect());
        let path = Path::Free(self.crates.types[name].path.clone());

        let (def, f) = match data.get("kind") {
            Some(k) if k.str() == Some("unit") => {
                let (mut def, mut f) = self.value(name, path, ret);
                f.generics = generics.iter().cloned().map(owned_generic).collect();
                def.generics = generics;
                (def, f)
            }
            Some(k) => {
                let Some(parts) = k.get("tuple") else { return };
                let scope = Scope {
                    docs: docs.clone(),
                    self_ty: None,
                    types,
                    associated: HashMap::new(),
                    is_result: false,
                    lifetimes: vec![],
                };
                let part = |s: &mut Self, p: &Json| s.ty(inner(docs.item(super::docs::id(p)?)?).1, &scope).ok();
                let params: Option<Vec<RustTy>> = parts.items().iter().map(|p| part(self, p)).collect();
                let Some(params) = params else { return };
                let mut def = self.declaration(name, &params, &ret);
                def.generics = generics.clone();
                let generics = generics.into_iter().map(owned_generic).collect();
                let lends = (0..params.len()).map(|i| (i, false)).collect();
                let f = RustFn {
                    path,
                    params,
                    ret,
                    generics,
                    is_unsafe: false,
                    is_value: false,
                    lends,
                    keeps: vec![],
                    to_threads: vec![],
                };
                (def, f)
            }
            None => return,
        };

        self.crates.fns.insert(name.into(), vec![f]);
        self.items.push(Stmt::Fns { rec: false, fns: vec![def] });
    }

    /// The type that a `type` line gives another name.
    /// The parameters that a use of this alias writes: `T` in
    /// `type Result<T, E = Error> = …`.
    fn alias_params(&mut self, docs: &Rc<Docs>, id: Id) -> Vec<String> {
        let Ok((docs, id)) = self.origin(docs, id) else { return vec![] };
        let Some(item) = docs.item(id) else { return vec![] };
        type_params(inner(item).1).into_iter().filter(|p| !p.1).map(|p| p.0).collect()
    }

    fn alias(&mut self, docs: &Rc<Docs>, id: Id) -> Result<RustTy, Refused> {
        let (docs, id) = self.origin(docs, id)?;
        let data = inner(docs.item(id).ok_or("rustdoc doesn't describe it")?).1;
        let params = type_params(data).into_iter().filter(|p| !p.1).map(|p| RustTy::Param(p.0)).collect();
        self.meaning(&docs, data, params)
    }

    /// What an alias stands for with these arguments.
    fn meaning(&mut self, docs: &Rc<Docs>, alias: &Json, args: Vec<RustTy>) -> Result<RustTy, Refused> {
        let scope = self.with_defaults(docs, alias, args, None)?.1;
        self.ty(alias.get("type").ok_or("a type is unknown")?, &scope)
    }

    /// All arguments of an alias or a trait, with the defaults of those that
    /// aren't given, and a scope that knows them by name.
    fn with_defaults(
        &mut self,
        docs: &Rc<Docs>,
        about: &Json,
        args: Vec<RustTy>,
        self_ty: Option<RustTy>,
    ) -> Result<(Vec<RustTy>, Scope), Refused> {
        let mut scope = Scope {
            docs: docs.clone(),
            self_ty,
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let mut args = args.into_iter();
        let mut all = Vec::new();

        for p in about.get("generics").and_then(|g| g.get("params")).map(|p| p.items()).unwrap_or_default() {
            let kind = p.get("kind").ok_or("a type is unknown")?;

            if kind.has("lifetime").is_some() {
                continue;
            }

            let default = kind.get("type").and_then(|t| t.has("default"));

            let arg = match (args.next(), default) {
                (Some(t), _) => t,
                (None, Some(default)) => self.ty(default, &scope)?,
                (None, None) => return Err("a type is unknown".into()),
            };

            all.push(arg.clone());
            scope.types.insert(name(p).to_string(), arg);
        }

        Ok((all, scope))
    }

    // A fixed-capacity string may have a size rustdoc hides. Copy its text
    // while the result is alive, without naming the type or guessing the size.
    fn derefs_to_str(&mut self, t: &Json, docs: &Rc<Docs>) -> bool {
        let Some(ty) = t.get("resolved_path").and_then(|p| p.get("id")).and_then(id) else { return false };
        let Ok((docs, ty)) = self.origin(docs, ty) else { return false };
        let Some(item) = docs.item(ty) else { return false };
        let data = inner(item).1;

        if lifetimes(data) != 0 || !numbers_in(data).contains(&true) {
            return false;
        }

        for imp in ids(data.get("impls")).into_iter().filter_map(|i| docs.item(i)) {
            let imp = inner(imp).1;
            let tr = imp.has("trait").and_then(|t| t.get("id")).and_then(id).and_then(|i| docs.declared(i));

            if !is_for_the_type(imp, ty) || !tr.is_some_and(|t| t.path == ["core", "ops", "deref", "Deref"]) {
                continue;
            }

            for item in ids(imp.get("items")).into_iter().filter_map(|i| docs.item(i)) {
                if name(item) == "Target"
                    && inner(item).1.get("type").and_then(|t| t.get("primitive")).and_then(Json::str) == Some("str")
                {
                    return true;
                }
            }
        }

        false
    }

    fn signature(&mut self, item: &Json, name: &str, path: Path, scope: &Scope) -> Result<(FnDef, RustFn), Refused> {
        let (_, data) = inner(item);
        let header = |key: &str| data.get("header").and_then(|h| h.get(key)).is_some_and(Json::is_true);

        if header("is_async") {
            return Err("it is `async`".into());
        }

        let sig = data.get("sig").ok_or("its signature is unknown")?;
        let inputs = sig.get("inputs").map(|i| i.items()).unwrap_or_default();
        let mut scope = scope.clone();
        let mut generics = Vec::new();
        let all = data.get("generics");
        let listed = all.and_then(|g| g.get("params")).map(|p| p.items()).unwrap_or_default();
        let is_number = |n: &str| {
            listed.iter().any(|p| super::docs::name(p) == n && p.get("kind").is_some_and(|k| k.get("const").is_some()))
        };
        // Later parameters may name earlier ones, and the other way around:
        // the plain ones are known first.
        let mut open = bounds_of(data);

        for (own, bounds) in &open {
            let t = match items_of(own, bounds, data) {
                // `J: IntoIterator`: what is in it is the parameter.
                Some(items) => RustTy::Iter(RustTy::Param(items).boxed()),
                None => RustTy::Param(own.clone()),
            };
            scope.types.insert(own.clone(), t);
        }

        for (own, bounds) in &open {
            if let Some(t) = self.from_bounds(bounds, &scope)? {
                scope.types.insert(own.clone(), t);
            }
        }

        // Once more, for the ones that named each other.
        for (own, bounds) in &open {
            match self.from_bounds(bounds, &scope)? {
                Some(t) => drop(scope.types.insert(own.clone(), t)),
                None => generics.push(items_of(own, bounds, data).unwrap_or_else(|| own.clone())),
            }
        }

        let items =
            open.iter().filter_map(|(own, bounds)| Some((items_of(own, bounds, data)?, bounds_of_items(own, data))));
        let items: Vec<_> = items.collect();
        open.extend(items);

        let mut receiver = None;
        let mut params = Vec::new();
        let mut texts = HashMap::new();
        // The trait of each `&dyn Trait`.
        let mut objects = Vec::new();
        self.usual.clear();

        for (i, input) in inputs.iter().enumerate() {
            let [pname, t] = input.items() else { return Err("its signature is unknown".into()) };
            let pname = pname.str().unwrap_or("");

            let written = t;

            // `impl Trait` that isn't one of the known shapes is one more
            // type parameter.
            let t = match t.get("impl_trait") {
                Some(bounds) => {
                    let bounds: Vec<&Json> = bounds.items().iter().collect();

                    match self.from_bounds(&bounds, &scope)? {
                        Some(t) => t,
                        None => {
                            let own = format!("Any{i}");
                            generics.push(own.clone());
                            open.push((own.clone(), bounds));
                            RustTy::Param(own)
                        }
                    }
                }
                // Any value will do for a `&dyn Trait` too.
                None => match (self.ty(t, &scope), dyn_param(t)) {
                    (t, Some((around, text)))
                        if t.as_ref().map_or(true, |t| t.is_object() || t.parts().iter().any(|t| t.is_unboxed())) =>
                    {
                        let own = format!("Any{i}");
                        generics.push(own.clone());
                        texts.insert(own.clone(), text);
                        objects.extend(dyn_traits(written).map(|t| (own.clone(), t)));
                        around(RustTy::Param(own).boxed())
                    }
                    (t, _) => t?,
                },
            };

            if i == 0 && pname == "self" {
                receiver = Some(match &t {
                    RustTy::Ref(true, _) => Receiver::RefMut,
                    RustTy::Ref(false, _) => Receiver::Ref,
                    t if Some(t) == scope.self_ty.as_ref() => Receiver::Value,
                    _ => return Err("its `self` is in a box".into()),
                });
            }

            params.push((pname.to_string(), t));
        }

        scope.is_result = true;

        let ret = match sig.has("output") {
            Some(t) => match self.ty(t, &scope) {
                Err(_) if self.derefs_to_str(t, &scope.docs) => RustTy::Text(Text::Str),
                result => result?,
            },
            None => RustTy::Unit,
        };

        // `fn union<S2>(&self, other: &Set<T, S2>) -> Union<T, S2>`, where the `S2` of the
        // other set is left out.
        let usual = std::mem::take(&mut self.usual);
        let ret = ret.with(&usual);
        params.iter_mut().for_each(|(_, t)| *t = t.with(&usual));

        // The type of an iterator around a callback can't be named, but its items can.
        let ret = self.without_callbacks(&ret).ok_or("its result stores a callback whose Rust type can't be named")?;
        let text = |own: &String| {
            let bounds = open.iter().find(|o| o.0 == *own).map(|o| o.1.as_slice()).unwrap_or_default();
            texts.get(own).copied().unwrap_or_else(|| text_as(bounds, ret.mentions(own)))
        };
        // In `where Uri: TryFrom<T>`, T needs a Rust representation too.
        let predicates = all.and_then(|g| g.get("where_predicates")).map(|p| borrows(p, &[])).unwrap_or_default();
        let mut shaped = Vec::new();

        for n in &generics {
            let bounds = open.iter().find(|o| o.0 == *n).map(|o| o.1.as_slice()).unwrap_or_default();
            let function = bounds.iter().find_map(|b| self.function_for(&scope.docs, bound(b)?.id?));
            let bounds: Vec<_> = bounds.iter().filter(|b| bound(b).is_none_or(|b| b.trait_ != "Sized")).collect();
            let is_free = bounds.is_empty()
                && !texts.contains_key(n)
                && !is_number(n)
                && !predicates.iter().any(|(p, _)| p.as_ref() == Some(n));
            let is_array =
                bounds.iter().any(|b| bound(b).and_then(|b| b.id).is_some_and(|b| self.is_for_arrays(&scope.docs, b)));
            shaped.push(Generic { name: n.clone(), text: text(n), is_free, function, is_array });
        }

        let generics = shaped;
        let mut bounds = Vec::new();

        for g in &generics {
            let asked = open.iter().filter(|o| o.0 == g.name).flat_map(|o| o.1.iter().copied());
            let asked: Vec<&Json> = asked.chain(objects.iter().filter(|o| o.0 == g.name).map(|o| o.1)).collect();
            let mut traits = Vec::new();

            for tr in asked.iter().filter_map(|b| bound(b)?.id) {
                let [alone, inside] = self.integers_for(&scope.docs, tr);

                for (integer, place) in [(alone, "integer"), (inside, "integers")] {
                    let Some(integer) = integer else { continue };
                    let key = format!("{place} {integer}");
                    self.shapes.insert(key.clone(), written_type(&RustTy::Prim(integer)));
                    traits.push(key);
                }
            }

            if let Some(t) = &g.function {
                let key = format!("function {}", self.shapes.len());
                self.shapes.insert(key.clone(), written_type(t));
                traits.push(key);
            }

            // A list for one of `is_array` is passed as an array, which can be `Copy`.
            let known = asked.iter().filter_map(|b| bound(b)).filter(|b| !(g.is_array && b.trait_ == "Copy"));
            traits.extend(known.filter_map(|b| self.asked_trait(&scope.docs, &g.name, &b, true)));

            let items = self.related(&g.name, &asked, data, &scope);

            if !traits.is_empty() || !items.is_empty() {
                bounds.push(Bound { param: g.name.clone(), traits, places: vec![], items });
            }
        }

        let written = params[receiver.is_some() as usize..]
            .iter()
            .enumerate()
            .map(|(i, (name, t))| {
                self.param(if name.is_empty() || name == "_" { format!("x{i}") } else { name.clone() }, t)
            })
            .collect::<Vec<_>>();
        let def = FnDef {
            is_unsafe: header("is_unsafe"),
            is_async: false,
            name: name.into(),
            generics: generics.iter().map(|g| g.name.clone()).collect(),
            receiver,
            unit_param: written.is_empty() && receiver.is_none(),
            params: written,
            ret: Some(written_type(&ret)),
            body: no_body(),
            span: self.span.clone(),
            bounds,
            listed_self: None,
            is_ignorable: false,
            docs: vec![],
        };
        let params = params.into_iter().map(|p| p.1).collect();
        let is_unsafe = def.is_unsafe;
        let lends = sig.has("output").map(|to| lends(&inputs, to, &scope.lifetimes)).unwrap_or_default();
        let keeps = keeps(&inputs, &scope.lifetimes);
        let to_threads = to_threads(&inputs, &bounds_of(data), &scope.docs);
        Ok((def, RustFn { path, params, ret, generics, is_unsafe, is_value: false, lends, keeps, to_threads }))
    }

    /// The name of a trait that a function asks for, if it can be known here which
    /// types don't have it. `own` is the type parameter. `far`: also one of another crate.
    fn asked_trait(&mut self, docs: &Rc<Docs>, own: &str, asked: &Bounded, far: bool) -> Option<String> {
        let id = asked.id?;
        let declared = docs.declared(id)?;

        if STD.contains(&declared.path[0].as_str()) {
            // `T: PartialEq<Q>` compares with another type.
            let is_other = asked.trait_.starts_with("Partial") && has_type_args(asked, own);
            let is_known = ASKED_OF_STD.contains(&asked.trait_.as_str()) && !is_other;

            if !is_known {
                return self.asked_with_type(docs, asked);
            }

            return self.trait_path(docs, id).map(|p| asked_name(&p));
        }

        // The impls of a `From<T>` can be in the crate of the `T`.
        if !(declared.own || far) || has_type_args(asked, "") {
            return None;
        }

        let (home, id) = self.origin(docs, id).ok()?;
        let name = asked_name(&self.trait_path(&home, id)?);
        Some(self.answered(name, |s| s.impls_of(&home, id)))
    }

    /// The same for a trait of Rust's library with a type in its brackets, as in
    /// `Into<Text>` and `AsRef<[u8]>`.
    fn asked_with_type(&mut self, docs: &Rc<Docs>, asked: &Bounded) -> Option<String> {
        let of = only_type_arg(asked.args)?;

        if asked.trait_ == "AsRef" {
            let item = of.get("slice")?.get("primitive")?.str()?;
            let list = Having::Type("Vector".into(), vec![Having::Type(item.into(), vec![])]);
            let text = (item == "u8").then(|| Having::Type("String".into(), vec![]));
            let name = asked_name(&format!("std::convert::AsRef<[{item}]>"));
            return Some(self.answered(name, |_| text.into_iter().chain([list]).collect()));
        }

        let path = of.get("resolved_path").filter(|p| !has_types(p.has("args")))?;
        let (home, id) = self.origin(docs, path.get("id").and_then(id)?).ok()?;
        let is_type = matches!(inner(home.item(id)?).0, "struct" | "enum");

        if asked.trait_ != "Into" || !is_type || STD.contains(&home.name.as_str()) {
            return None;
        }

        let shown = self.trait_path(&home, id)?;
        let name = format!("{}<{shown}>", asked_name("std::convert::Into"));
        Some(self.answered(name, |s| s.made_into(&home, id)))
    }

    /// Keeps the types that have the trait `name`.
    fn answered(&mut self, name: String, all: impl FnOnce(&mut Self) -> Vec<Having>) -> String {
        if !self.asked.contains_key(&name) {
            // An impl can ask for the same trait again.
            self.asked.insert(name.clone(), vec![]);
            let all = all(self);
            self.asked.insert(name.clone(), all);
        }

        name
    }

    /// The types that a value of this type of a crate can be made from. Only that crate
    /// can say so for the types of Rust's library.
    fn made_into(&mut self, docs: &Rc<Docs>, ty: Id) -> Vec<Having> {
        if docs.hides_impls {
            return vec![Having::With(vec![])];
        }

        let is_it = |t: &Json| t.get("resolved_path").and_then(|p| p.get("id")).and_then(id) == Some(ty);
        let mut all = Vec::new();

        for (from, into, imp) in docs.conversions() {
            if is_it(into) {
                let params = self.params_of(docs, imp);
                all.push(having(from, &params, docs));
            }
        }

        all
    }

    /// What `own`, a type parameter of a function, has to do with another type: the `Q`
    /// of `K: Borrow<Q>` with the `K`, and the `S` of `S: Sum<T>` with the `T`.
    fn related(&mut self, own: &str, bounds: &[&Json], data: &Json, scope: &Scope) -> Vec<(String, Type)> {
        let mut found = Vec::new();

        for b in bounds.iter().filter_map(|b| bound(b)) {
            let krate = b.id.and_then(|id| scope.docs.declared(id)).map_or("", |d| d.path[0].as_str());

            let name = match b.trait_.as_str() {
                "Sum" | "Product" if STD.contains(&krate) => &b.trait_,
                "Equivalent" if krate == "equivalent" => "Borrow",
                _ => continue,
            };

            // `S: Sum<T> + Sum<S>`
            let other = only_type_arg(b.args).filter(|t| t.get("generic").and_then(Json::str) != Some(own));
            found.extend(other.map(|t| (name.to_string(), t)));
        }

        for (t, bounds) in predicates(data) {
            let is_own = |b: &Bounded| {
                b.trait_ == "Borrow" && only_type_arg(b.args).and_then(|t| t.get("generic")?.str()) == Some(own)
            };

            if bounds.iter().filter_map(bound).any(|b| is_own(&b)) {
                found.push(("Borrow".into(), t));
            }
        }

        let mut related = Vec::new();

        for (name, t) in found {
            if let Ok(t) = self.ty(t, scope) {
                related.push((format!("{ASKED}{name}"), written_type(&t)));
            }
        }

        related
    }

    /// What the `where` of a method asks of the type parameters around it, as in
    /// `where K: Ord` and `where Self::Item: Ord`. One of the method itself can have
    /// the same name.
    fn asked_around(&mut self, data: &Json, scope: &Scope) -> Vec<(String, String)> {
        let own = type_params(data);
        let mut out = Vec::new();

        for (t, bounds) in predicates(data) {
            let generic = t.get("generic").and_then(Json::str);

            let is_around = match generic {
                Some(g) => !own.iter().any(|p| p.0 == g),
                None => t.get("qualified_path").is_some(),
            };

            if !is_around {
                continue;
            }

            let Ok(RustTy::Param(param)) = self.ty(t, scope) else { continue };

            for b in bounds.iter().filter_map(bound) {
                let tr = self.asked_trait(&scope.docs, generic.unwrap_or_default(), &b, true);
                out.extend(tr.map(|tr| (param.clone(), tr)));
            }
        }

        out
    }

    /// The types that have this trait. Only its own crate can give it to those of
    /// Rust's library.
    fn impls_of(&mut self, docs: &Rc<Docs>, tr: Id) -> Vec<Having> {
        if docs.hides_impls {
            return vec![Having::With(vec![])];
        }

        let mut all = Vec::new();

        for id in ids(docs.item(tr).and_then(|i| inner(i).1.get("implementations"))) {
            let Some(imp) = docs.item(id).map(|i| inner(i).1) else { continue };
            let Some(of) = imp.get("for") else { continue };
            let params = self.params_of(docs, imp);
            all.push(having(of, &params, docs));
        }

        all
    }

    /// The type parameters of an impl, and the traits that they need.
    fn params_of(&mut self, docs: &Rc<Docs>, imp: &Json) -> HashMap<String, Vec<String>> {
        let mut params = HashMap::new();

        for (own, bounds) in bounds_of(imp) {
            let traits = bounds.iter().filter_map(|b| self.asked_trait(docs, &own, &bound(b)?, false)).collect();
            params.insert(own, traits);
        }

        params
    }

    /// The only type of number that has this trait of a crate, if there is one and
    /// it is an integer. A `0` for such a parameter can be nothing else: rusqlite's
    /// `row.get 0` takes a `usize` or a name.
    ///
    /// Then the same for the numbers in a list or a tuple: `(2, 2)` for tch's
    /// `Shape`, which arrays and tuples of `i64` have.
    fn integers_for(&mut self, docs: &Rc<Docs>, tr: Id) -> [Option<String>; 2] {
        let Some((docs, tr)) = self.origin(docs, tr).ok().filter(|o| !STD.contains(&o.0.name.as_str())) else {
            return [None, None];
        };
        let implementations = ids(docs.item(tr).and_then(|i| inner(i).1.get("implementations")));
        let all: Vec<&Json> = implementations.iter().filter_map(|i| inner(docs.item(*i)?).1.get("for")).collect();

        if all.iter().any(|of| of.has("generic").is_some()) {
            return [None, None];
        }

        let (alone, inside): (Vec<&Json>, Vec<&Json>) = all.into_iter().partition(|of| of.get("primitive").is_some());
        [only_integer(&alone), only_integer(&inside)]
    }

    /// Does an array have this trait of a crate, but not a `Vec`? rusqlite's
    /// `Params` is such a trait.
    fn is_for_arrays(&mut self, docs: &Rc<Docs>, tr: Id) -> bool {
        let Some((docs, tr)) = self.origin(docs, tr).ok().filter(|o| !STD.contains(&o.0.name.as_str())) else {
            return false;
        };
        let implementations = ids(docs.item(tr).and_then(|i| inner(i).1.get("implementations")));
        let all = implementations.iter().filter_map(|i| inner(docs.item(*i)?).1.get("for"));
        let mut has_array = false;

        for of in all {
            let is_vec = of.get("resolved_path").and_then(|p| p.get("path")?.str()).is_some_and(|p| p.ends_with("Vec"));

            if is_vec || of.has("generic").is_some() {
                return false;
            }

            has_array |= of.has("array").is_some();
        }

        has_array
    }

    /// The function that has this trait, if one does: regex's `Replacer` is
    /// there for text, and for `FnMut(&Captures) -> T`.
    fn function_for(&mut self, docs: &Rc<Docs>, tr: Id) -> Option<RustTy> {
        let (docs, tr) = self.origin(docs, tr).ok().filter(|o| !STD.contains(&o.0.name.as_str()))?;

        for id in ids(inner(docs.item(tr)?).1.get("implementations")) {
            let Some(imp) = docs.item(id).map(|i| inner(i).1) else { continue };
            let Some(of) = imp.get("for").and_then(|f| f.get("generic")).and_then(Json::str) else { continue };
            let bounds = bounds_of(imp);
            let mut scope = Scope {
                docs: docs.clone(),
                self_ty: None,
                types: HashMap::new(),
                associated: HashMap::new(),
                is_result: false,
                lifetimes: vec![],
            };

            for (p, bounds) in bounds.iter().filter(|b| b.0 != of) {
                // It makes a value of its own, so text is a `String`.
                let t = match self.from_bounds(bounds, &scope) {
                    Ok(Some(RustTy::Ref(false, t))) if matches!(*t, RustTy::Text(_)) => RustTy::Text(Text::String),
                    Ok(Some(t)) => t,
                    _ => continue,
                };

                scope.types.insert(p.clone(), t);
            }

            let bounds = &bounds.iter().find(|b| b.0 == of)?.1;

            if let Ok(Some(t @ RustTy::Fn(..))) = self.from_bounds(bounds, &scope) {
                if !t.any(&|t| matches!(t, RustTy::Param(_))) {
                    return Some(t);
                }
            }
        }

        None
    }

    // ------------------------------------------------------------- traits

    /// The methods of a trait for the types that Nozomi has itself: a list can
    /// `shuffle` because of `impl<T> SliceRandom for [T]`.
    fn trait_methods(&mut self, p: &Pending, members: &HashSet<String>) {
        let Some(about) = p.docs.item(p.id).map(|i| inner(i).1) else { return };

        for id in ids(about.get("implementations")) {
            let Some(imp) = p.docs.item(id).map(|i| inner(i).1) else { continue };

            if !imp.get("is_negative").is_some_and(Json::is_true) {
                // One that can't be used is as good as none.
                let _ = self.trait_methods_for(p, about, imp, members);
            }
        }
    }

    fn trait_methods_for(
        &mut self,
        p: &Pending,
        about: &Json,
        imp: &Json,
        members: &HashSet<String>,
    ) -> Result<(), Refused> {
        let mut scope = Scope {
            docs: p.docs.clone(),
            self_ty: None,
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let mut bounds = bounds_of(imp);

        for (p, bounds) in &mut bounds {
            let iterates = bounds.iter().filter_map(|b| bound(b)).any(|b| b.trait_ == "Iterator");
            // A method of the trait can have a `T` of its own.
            let own = if iterates { "Item".to_string() } else { format!("{p}_") };
            let t = RustTy::Param(own.clone());
            scope.types.insert(std::mem::replace(p, own), if iterates { RustTy::Iter(t.boxed()) } else { t });
        }

        let of = self.ty(imp.get("for").ok_or("a type is unknown")?, &scope)?;

        match &of {
            RustTy::Named(..) | RustTy::Error | RustTy::Fn(..) | RustTy::Ref(..) | RustTy::Box(_) => return Ok(()),
            RustTy::Slice(t) | RustTy::Iter(t) => {
                scope.associated.extend(["Output", "Item"].map(|n| (n.to_string(), (**t).clone())));
            }
            _ => {}
        }

        scope.self_ty = Some(of.clone());
        let args = self.args(imp.get("trait").ok_or("a trait is unknown")?, &scope)?;
        let own = ids(imp.get("items"));
        let own: Vec<&Json> = own.iter().filter_map(|id| p.docs.item(*id)).collect();

        for item in &own {
            if let ("assoc_type", t) = inner(item) {
                if let Some(t) = t.has("type").and_then(|t| self.ty(t, &scope).ok()) {
                    scope.associated.insert(name(item).into(), t);
                }
            }
        }

        let provided = ids(about.get("items"));
        let provided = provided.iter().filter_map(|id| p.docs.item(*id));
        let provided = provided.filter(|i| !own.iter().any(|o| name(o) == name(i)));
        let mut trait_scope = scope.clone();
        trait_scope.types.extend(type_params(about).into_iter().map(|p| p.0).zip(args.iter().cloned()));
        let all: Vec<(&Json, &Scope)> =
            own.iter().map(|i| (*i, &scope)).chain(provided.map(|i| (i, &trait_scope))).collect();
        for (item, scope) in all {
            let method = name(item);

            if inner(item).0 != "function" || !members.contains(method) {
                continue;
            }

            let version = *self.versions.entry(method.to_string()).or_default();
            let full = format!("Rust.({method}).{version}");
            let path = Path::Method(of.clone(), Some((rust_path(&p.name), args.clone())), method.into());

            let (mut def, mut f) = match self.signature(item, &full, path, scope) {
                Ok(both) => both,
                Err(why) => {
                    self.refused.insert(format!("({method})"), why);
                    continue;
                }
            };

            if def.receiver.take().is_none() {
                continue;
            }

            // `Unique<Self>` has no name for a list, but it gives items.
            let unnamed = |t: &RustTy| match t {
                RustTy::Named(_, ts) => ts.iter().any(|t| t.any(&|t| matches!(t, RustTy::Iter(_)))),
                RustTy::Ref(_, t) => matches!(**t, RustTy::Iter(_)),
                _ => false,
            };

            if unnamed(&f.ret) {
                let Some(item) = self.items_of(&f.ret) else {
                    self.refused.insert(format!("({method})"), "the type it returns has no name in Nozomi".into());
                    continue;
                };
                f.ret = RustTy::Iter(item.boxed());
                def.ret = Some(written_type(&f.ret));
            }

            if f.params.iter().chain([&f.ret]).any(|t| t.any(&unnamed)) {
                continue;
            }

            def.unit_param = false;
            def.params.insert(0, self.param("self".into(), &f.params[0]));
            add_generics(&mut def, &mut f, &of, &bounds);

            for (param, tr) in self.asked_around(inner(item).1, scope) {
                if !def.generics.contains(&param) {
                    continue;
                }

                match def.bounds.iter_mut().find(|b| b.param == param) {
                    Some(b) => b.traits.push(tr),
                    None => def.bounds.push(Bound { param, traits: vec![tr], places: vec![], items: vec![] }),
                }
            }

            // `impl<T: Send> IntoParallelIterator for Vec<T>`
            for (tr, shared) in [("Send", false), ("Sync", true)] {
                if !bounds.is_empty() && bounds.iter().all(|(_, bounds)| asks_std(bounds, tr, &p.docs)) {
                    f.to_threads.push((0, shared));
                }
            }

            *self.versions.entry(method.to_string()).or_default() += 1;
            self.crates.fns.insert(full, vec![f]);
            self.items.push(Stmt::Fns { rec: false, fns: vec![def] });
        }

        Ok(())
    }

    /// A result with the items of each iterator that keeps a callback, as rusqlite's
    /// `MappedRows` does. `None` if something else keeps one.
    fn without_callbacks(&mut self, t: &RustTy) -> Option<RustTy> {
        let keeps =
            |t: &RustTy| matches!(t, RustTy::Named(_, args) if args.iter().any(|a| matches!(a, RustTy::Fn(..))));
        if keeps(t) {
            return self.items_of(t).map(|item| RustTy::Iter(item.boxed()));
        }

        match t {
            RustTy::Option(t) => Some(RustTy::Option(self.without_callbacks(t)?.boxed())),
            RustTy::Result(a, b) if !b.any(&keeps) => {
                Some(RustTy::Result(self.without_callbacks(a)?.boxed(), b.clone()))
            }
            t => (!t.any(&keeps)).then(|| t.clone()),
        }
    }

    /// The items of an iterator that a crate declares.
    fn items_of(&mut self, t: &RustTy) -> Option<RustTy> {
        let RustTy::Named(name, args) = t else { return None };
        let (docs, id) = self.homes.get(name)?.clone();
        let data = inner(docs.item(id)?).1;

        for imp in ids(data.get("impls")).into_iter().filter_map(|id| docs.item(id)).map(|i| inner(i).1) {
            let tr = imp.has("trait").and_then(|t| t.get("path")).and_then(Json::str).unwrap_or("");

            if tr.rsplit("::").next() != Some("Iterator") || !is_for_the_type(imp, id) {
                continue;
            }

            let names = type_params(imp).into_iter().map(|p| (p.0.clone(), RustTy::Param(p.0)));
            let mut scope = Scope {
                docs: docs.clone(),
                self_ty: None,
                types: names.collect(),
                associated: HashMap::new(),
                is_result: false,
                lifetimes: vec![],
            };
            let RustTy::Named(_, params) = self.ty(imp.get("for")?, &scope).ok()? else { return None };

            for (p, t) in params.iter().zip(args) {
                if let RustTy::Param(p) = p {
                    scope.types.insert(p.clone(), t.clone());
                }
            }

            // `impl<T, F: FnMut(&Row) -> Result<T>> Iterator for Rows<F>`: the callback
            // says what `T` is.
            for (p, bounds) in bounds_of(imp) {
                let Some(RustTy::Fn(_, given, _)) = scope.types.get(&p).cloned() else { continue };

                if let Ok(Some(RustTy::Fn(_, made, _))) = self.from_bounds(&bounds, &scope) {
                    learn(&made, &given, &mut scope.types);
                }
            }

            let item =
                ids(imp.get("items")).into_iter().filter_map(|id| docs.item(id)).find(|i| self::name(i) == "Item")?;
            return self.ty(inner(item).1.get("type")?, &scope).ok();
        }

        None
    }

    /// What a `for` over this type gives, if it only has `IntoIterator`.
    fn loops(&mut self, p: &Pending, data: &Json, scope: &Scope) -> Vec<FnDef> {
        let mut out = Vec::new();

        for id in ids(data.get("impls")) {
            let Some(imp) = p.docs.item(id).map(|i| inner(i).1) else { continue };
            let tr = imp.has("trait").and_then(|t| t.get("path")).and_then(Json::str).unwrap_or("");

            if tr.rsplit("::").next() != Some("IntoIterator") || imp.has("blanket_impl").is_some() {
                continue;
            }

            let Some(of) = imp.get("for") else { continue };
            let lent = of.get("borrowed_ref").filter(|r| !r.get("is_mutable").is_some_and(Json::is_true));
            let is_owned = is_for_the_type(imp, p.id);

            if lent.is_none() && !is_owned {
                continue;
            }

            let own = Scope { types: HashMap::new(), ..scope.clone() };
            let Ok(RustTy::Named(_, names)) = self.ty(lent.and_then(|r| r.get("type")).unwrap_or(of), &own) else {
                continue;
            };
            let item = ids(imp.get("items")).into_iter().filter_map(|id| p.docs.item(id)).find(|i| name(i) == "Item");
            let Some(Ok(item)) = item.and_then(|i| inner(i).1.get("type")).map(|t| self.ty(t, &own)) else {
                continue;
            };
            // The impl has its own names for the type's parameters.
            let Some(RustTy::Named(_, params)) = &scope.self_ty else { continue };
            let names = names.iter().zip(params).filter_map(|(n, t)| match n {
                RustTy::Param(n) => Some((n.clone(), t.clone())),
                _ => None,
            });
            let item = item.with(&names.collect());
            let key = if is_owned { ITEM } else { LENT_ITEM };

            // One type can be walked in several ways, as `Grid<2>` and `Grid<3>`.
            if self.crates.fns.contains_key(&format!("{}.{key}", p.name)) {
                continue;
            }

            let of = scope.self_ty.clone().expect("checked just now");
            let (mut def, f) = self.value(key, Path::Method(of, None, key.into()), item);
            (def.receiver, def.unit_param) = (Some(Receiver::Value), false);
            self.crates.fns.insert(format!("{}.{key}", p.name), vec![f]);
            out.push(def);
        }

        out
    }

    fn param(&self, name: String, t: &RustTy) -> Param {
        let pat = Pat { kind: PatKind::Bind { name, mutable: false }, span: self.span.clone() };
        Param { pat, label: None, default: None, ty: Some(written_type(t)) }
    }

    // ------------------------------------------------------------- operators

    /// The operators of the types so far, those of a number with one of them
    /// included: `2.0 * v`.
    fn operators(&mut self, members: &HashSet<String>) {
        let mut crates: Vec<Rc<Docs>> = self.docs.values().cloned().collect();
        crates.sort_by(|a, b| a.name.cmp(&b.name));

        for docs in crates {
            // `&path / "name"` rather than `&mut path / "name"`, where a type has both.
            let mut operators = docs.operators.clone();
            operators.sort_by_key(|(id, _)| docs.item(*id).is_some_and(is_for_changing));

            for (id, key) in operators {
                let Some(imp) = docs.item(id).map(|i| inner(i).1).filter(|_| members.contains(key)) else { continue };
                let right = imp.has("trait").and_then(|t| t.has("args")?.get("angle_bracketed")?.get("args"));
                let right = right.and_then(|a| a.items().first()?.get("type"));
                let known = |t: &Json| {
                    let t = t.get("borrowed_ref").and_then(|t| t.get("type")).unwrap_or(t);
                    let id = t.get("resolved_path").and_then(|p| p.get("id")).and_then(super::docs::id);
                    id.and_then(|id| docs.declared(id)).is_some_and(|d| self.names.contains_key(&d.path))
                };
                let Some(left) = imp.get("for") else { continue };
                let wanted = known(left) || left.get("primitive").is_some() && right.is_some_and(known);

                if wanted && self.operators.insert((docs.name.clone(), id)) {
                    // One that can't be used is as good as none.
                    let _ = self.operator(&docs, imp, key);
                }
            }
        }
    }

    fn operator(&mut self, docs: &Rc<Docs>, imp: &Json, key: &'static str) -> Result<(), Refused> {
        let mut scope = Scope {
            docs: docs.clone(),
            self_ty: None,
            types: HashMap::new(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let bounds = bounds_of(imp);

        for (p, _) in &bounds {
            scope.types.insert(p.clone(), RustTy::Param(p.clone()));
        }

        for (p, bounds) in &bounds {
            if let Some(t) = self.from_bounds(bounds, &scope)? {
                scope.types.insert(p.clone(), t);
            }
        }

        let left = self.ty(imp.get("for").ok_or("a type is unknown")?, &scope)?;
        scope.self_ty = Some(left.clone());
        let tr = imp.get("trait").ok_or("a trait is unknown")?;
        let args = self.args(tr, &scope)?;
        let of = OPERATORS.iter().find(|o| o.1 == key).map_or("", |o| o.0);
        let items = ids(imp.get("items"));
        let items: Vec<&Json> = items.iter().filter_map(|id| docs.item(*id)).collect();

        for item in &items {
            if let ("assoc_type", t) = inner(item) {
                scope.associated.insert(name(item).into(), self.ty(t.get("type").ok_or("a type is unknown")?, &scope)?);
            }
        }

        // `IndexMut` returns the `Output` of `Index`.
        if key == INDEX_MUT {
            let index = docs.operators.iter().filter(|o| o.1 == INDEX).filter_map(|o| docs.item(o.0));

            for other in index.map(|i| inner(i).1).filter(|i| i.get("for") == imp.get("for")) {
                let same = |i: &Json| i.get("trait").and_then(|t| t.get("args")).cloned();
                let own = ids(other.get("items")).into_iter().filter_map(|id| docs.item(id));

                for item in own.filter(|_| same(other) == same(imp)) {
                    if let ("assoc_type", t) = inner(item) {
                        let t = self.ty(t.get("type").ok_or("a type is unknown")?, &scope)?;
                        scope.associated.insert(name(item).into(), t);
                    }
                }
            }
        }

        let item = items.iter().find(|i| inner(i).0 == "function").ok_or("it has no function")?;
        let version = *self.versions.entry(key.into()).or_default();
        let full = format!("Rust.{key}.{version}");
        let path = Path::Method(left.clone(), Some((format!("::std::ops::{of}"), args)), name(item).into());
        let (mut def, mut f) = self.signature(item, &full, path, &scope)?;
        // An ordinary function: the value on the left is its first parameter.
        def.receiver = None;
        def.params.insert(0, self.param("left".into(), &f.params[0]));
        add_generics(&mut def, &mut f, &left, &bounds);
        *self.versions.entry(key.into()).or_default() += 1;
        self.crates.fns.insert(full, vec![f]);
        self.items.push(Stmt::Fns { rec: false, fns: vec![def] });
        Ok(())
    }

    // ------------------------------------------------------------- structs and enums

    fn define(&mut self, p: &Pending, members: &HashSet<String>) {
        if p.name.contains(OBJECT) {
            return self.define_object(p, members);
        }

        let Some(item) = p.docs.item(p.id) else { return };
        let (kind, data) = inner(item);
        let generics: Vec<String> = type_params(data).into_iter().filter(|g| !g.1).map(|g| g.0).collect();
        let self_ty = RustTy::Named(p.name.clone(), generics.iter().map(|g| RustTy::Param(g.clone())).collect());
        let scope = Scope {
            docs: p.docs.clone(),
            self_ty: Some(self_ty.clone()),
            types: generics.iter().map(|g| (g.clone(), RustTy::Param(g.clone()))).collect(),
            associated: HashMap::new(),
            is_result: false,
            lifetimes: vec![],
        };
        let mut fields = HashMap::new();
        let mut field = |s: &mut Self, scope: &Scope, id: Id, key: String| -> Option<(String, Type)> {
            let item = p.docs.item(id)?;
            let t = s.ty(inner(item).1, scope).ok()?;
            let written = written_type(&t);
            fields.insert(key, t);
            Some((name(item).to_string(), written))
        };
        let mut partial = HashSet::new();
        let deriving = self.traits(p, data);

        if kind == "struct" {
            let mut shown: Vec<(String, Type)> = Vec::new();
            let mut show = |s: &mut Self, scope: &Scope, data: &Json| {
                let kind = data.get("kind");
                let plain = kind.and_then(|k| k.get("plain"));
                let all = plain.and_then(|k| k.get("fields")).or(kind.and_then(|k| k.get("tuple")));
                let mut whole = !plain.is_some_and(has_hidden);

                for id in all.map(|a| a.items()).unwrap_or_default().iter().map(super::docs::id) {
                    let item = id.and_then(|id| p.docs.item(id));
                    let Some((id, n)) = id.zip(item.map(|i| name(i).to_string())) else {
                        whole = false;
                        continue;
                    };

                    if !shown.iter().any(|f| f.0 == n) {
                        let found = field(s, scope, id, n);
                        whole &= found.is_some();
                        shown.extend(found);
                    }
                }

                whole
            };

            if !show(self, &scope, data) || is_non_exhaustive(item) {
                partial.insert(String::new());
            }

            // The `x` of a `Vec4` is a field of a private type behind it.
            if let Some(target) = self.private_target(p, data, &scope) {
                show(self, &target.0, target.1);
            }

            self.items.push(Stmt::Struct(StructDef {
                name: p.name.clone(),
                generics: generics.clone(),
                fields: shown,
                deriving,
                attributes: vec![],
                is_distinct: false,
                span: self.span.clone(),
            }));
        } else {
            let mut variants = Vec::new();
            let listed = ids(data.get("variants"));
            let mut hidden = is_non_exhaustive(item) || data.get("has_stripped_variants").is_some_and(Json::is_true);

            for id in listed {
                let Some(v) = p.docs.item(id) else { continue };
                let shape = inner(v).1.get("kind");
                let n = name(v).to_string();

                let payload = match shape.and_then(Json::only) {
                    None => Some(VariantPayload::None),
                    Some(("tuple", parts)) => {
                        let parts = parts.items().iter().enumerate();
                        let types: Option<Vec<Type>> = parts
                            .map(|(i, part)| Some(field(self, &scope, super::docs::id(part)?, format!("{n}.{i}"))?.1))
                            .collect();
                        types.map(VariantPayload::Tuple)
                    }
                    Some((_, data)) => {
                        let mut whole = !has_hidden(data) && !is_non_exhaustive(v);
                        let mut fields = Vec::new();

                        for id in ids(data.get("fields")) {
                            let named = p.docs.item(id).map(|f| format!("{n}.{}", name(f)));
                            let found = named.and_then(|key| field(self, &scope, id, key));
                            whole &= found.is_some();
                            fields.extend(found);
                        }

                        if !whole {
                            partial.insert(n.clone());
                        }

                        Some(VariantPayload::Record(fields))
                    }
                };

                match payload {
                    Some(payload) => variants.push(VariantDef { name: n, payload, from: false }),
                    None => hidden = true,
                }
            }

            if hidden {
                // Never matched by name, so a `match` needs a `_` arm.
                variants.push(VariantDef { name: "_".into(), payload: VariantPayload::None, from: false });
            }

            self.items.push(Stmt::Enum(EnumDef {
                name: p.name.clone(),
                generics: generics.clone(),
                variants,
                attributes: vec![],
                deriving,
                span: self.span.clone(),
            }));
        }

        if let Some(t) = self.crates.types.get_mut(&p.name) {
            t.lifetimes = lifetimes(data);
            t.fields = fields;
            t.partial = partial;
            t.numbers = numbers_in(data);
        }

        self.methods(p, data, &scope, members);
        let loops = self.loops(p, data, &scope);

        if !loops.is_empty() {
            self.items.push(Stmt::Impl(ImplDef {
                trait_name: None,
                ty: written_type(&self_ty),
                bounds: generics
                    .into_iter()
                    .map(|param| Bound { param, traits: vec![], places: vec![], items: vec![] })
                    .collect(),
                items: vec![Stmt::Fns { rec: false, fns: loops }],
                span: self.span.clone(),
            }));
        }
    }

    /// The type a `Deref` leads to, if the program can't name it.
    fn private_target<'d>(&mut self, p: &'d Pending, data: &Json, scope: &Scope) -> Option<(Scope, &'d Json)> {
        for id in ids(data.get("impls")) {
            let Some(imp) = p.docs.item(id).map(|i| inner(i).1) else { continue };
            let Some(tr) = imp.has("trait").and_then(|t| t.get("path")).and_then(Json::str) else { continue };

            if tr.rsplit("::").next() != Some("Deref") || !is_for_the_type(imp, p.id) {
                continue;
            }

            let target = ids(imp.get("items")).into_iter().find_map(|id| match inner(p.docs.item(id)?) {
                ("assoc_type", t) => t.get("type"),
                _ => None,
            })?;
            let path = target.get("resolved_path")?;

            if self.ty(target, scope).is_ok() {
                return None;
            }

            let (_, about) = inner(p.docs.item(path.get("id").and_then(super::docs::id)?)?);
            let args = self.args(path, scope).ok()?;
            let types = type_params(about).into_iter().map(|p| p.0).zip(args).collect();
            return Some((Scope { types, ..scope.clone() }, about));
        }

        None
    }

    /// The `Target` of the `Deref` that this kind of the type has.
    fn deref_target(&mut self, p: &Pending, of: &RustTy, scope: &Scope) -> Option<RustTy> {
        let data = inner(p.docs.item(p.id)?).1;

        for id in ids(data.get("impls")) {
            let Some(imp) = p.docs.item(id).map(|i| inner(i).1) else { continue };
            let tr = imp.has("trait").and_then(|t| t.get("path")).and_then(Json::str).unwrap_or("");

            if tr.rsplit("::").next() != Some("Deref") || !is_for_the_type(imp, p.id) {
                continue;
            }

            let Some(is_for) = imp.get("for").and_then(|t| self.ty(t, scope).ok()) else { continue };
            let Some(known) = is_for.filled_as(of) else { continue };
            let target = ids(imp.get("items")).into_iter().find_map(|id| match inner(p.docs.item(id)?) {
                ("assoc_type", t) => t.get("type"),
                _ => None,
            })?;
            return Some(self.ty(target, scope).ok()?.with(&known));
        }

        None
    }

    /// The Nozomi traits a type has.
    fn traits(&mut self, p: &Pending, data: &Json) -> Vec<String> {
        let mut out = Vec::new();

        for id in ids(data.get("impls")) {
            let Some(imp) = p.docs.item(id).map(|i| inner(i).1) else { continue };

            if imp.has("blanket_impl").is_some() || !is_for_the_type(imp, p.id) {
                continue;
            }

            let Some(tr) = imp.has("trait").and_then(|t| t.get("path")).and_then(Json::str) else { continue };
            let short = tr.rsplit("::").next().unwrap_or(tr);
            let ty = self.crates.types.get_mut(&p.name).expect("defined types are listed");

            match short {
                "Copy" => ty.copy_if = parameters_with(imp, "Copy"),
                "Clone" => (ty.clone, ty.clone_if) = (true, parameters_with(imp, "Clone")),
                "Send" => ty.send = on_threads(imp),
                "Sync" => ty.sync = on_threads(imp),
                "Display" => ty.display = true,
                "Debug" => ty.debug = true,
                _ => {}
            }

            let nozomi = match short {
                "PartialEq" => "Eq",
                "Copy" | "Clone" | "Ord" | "Hash" | "Display" => short,
                _ => continue,
            };

            if !out.iter().any(|o| o == nozomi) {
                out.push(nozomi.to_string());
            }
        }

        out
    }

    fn methods(&mut self, p: &Pending, data: &Json, scope: &Scope, members: &HashSet<String>) {
        let wanted = |n: &str| members.contains(n) || matches!(n, "next" | "deref" | "deref_mut");
        // The methods of the type itself come before those of traits.
        let mut taken = Taken::new();

        for inherent in [true, false] {
            for id in ids(data.get("impls")) {
                let Some(imp) = p.docs.item(id).map(|i| inner(i).1) else { continue };
                let tr = imp.has("trait");
                let flag = |key: &str| imp.get(key).is_some_and(Json::is_true);

                if tr.is_none() != inherent || flag("is_synthetic") || flag("is_negative") {
                    continue;
                }

                let own = ids(imp.get("items"));
                let own: Vec<&Json> = own.iter().filter_map(|id| p.docs.item(*id)).collect();
                let provided = imp.get("provided_trait_methods").map(|m| m.items()).unwrap_or_default();
                let mut names = own.iter().map(|i| name(i)).chain(provided.iter().filter_map(Json::str));

                if !names.any(wanted) {
                    continue;
                }

                let blanket = imp.has("blanket_impl").is_some();

                if !blanket && !is_for_the_type(imp, p.id) {
                    continue;
                }

                let trait_id = tr.and_then(|t| t.get("id")).and_then(super::docs::id);
                let _ = self.impl_methods(p, imp, trait_id, blanket, &own, scope, &wanted, &mut taken);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn impl_methods(
        &mut self,
        p: &Pending,
        imp: &Json,
        trait_id: Option<Id>,
        blanket: bool,
        own: &[&Json],
        scope: &Scope,
        wanted: &impl Fn(&str) -> bool,
        taken: &mut Taken,
    ) -> Result<(), Refused> {
        let self_ty = scope.self_ty.clone().unwrap_or(RustTy::Unit);
        let mut scope = Scope { types: HashMap::new(), ..scope.clone() };
        let mut params: Vec<String> = type_params(imp).into_iter().map(|p| p.0).collect();

        if blanket {
            // `impl<R: RngCore> Rng for R`: `R` is this type.
            let Some(of) = imp.has("blanket_impl").and_then(|b| b.get("generic")).and_then(Json::str) else {
                return Ok(());
            };
            scope.types.insert(of.into(), self_ty.clone());
            params = match &self_ty {
                RustTy::Named(_, args) => {
                    args.iter().filter_map(|a| if let RustTy::Param(p) = a { Some(p.clone()) } else { None }).collect()
                }
                _ => vec![],
            };
        } else {
            // `impl Table<u8>` is about one kind of table.
            let of = imp.get("for").ok_or("a type is unknown")?;
            self.usual.clear();
            scope.self_ty = Some(self.ty(of, &scope)?);
            scope.types.extend(self.usual.drain());
            scope.lifetimes = borrows(of, &[]).into_iter().filter_map(|b| b.0).collect();
        }

        let of = scope.self_ty.clone().unwrap_or(RustTy::Unit);
        let mut from_trait = None;
        let mut trait_docs = None;

        if let Some(id) = trait_id {
            let declared = p.docs.declared(id).ok_or("a trait is unknown")?;
            let short = declared.path.last().map(|s| s.as_str()).unwrap_or("");
            let std = STD.contains(&declared.path[0].as_str());
            // Operators are written as such.
            let is_operator = OPERATORS.iter().any(|o| o.0 == short);

            if std && (blanket || is_operator || OWN_WAY.contains(&short)) {
                return Ok(());
            }

            let public = self.trait_path(&p.docs, id).ok_or("its trait can't be named")?;
            let tr = imp.get("trait").ok_or("a trait is unknown")?;
            let args = self.args(tr, &scope)?;
            let imported = self.traits.iter().any(|t| t.docs.declared(t.id).is_some_and(|d| d.path == declared.path));

            if !std || imported {
                let origin = if declared.own { p.docs.clone() } else { self.docs(&declared.path[0])? };
                let own_id = if declared.own { Some(id) } else { origin.find(&declared.path) };

                if let Some(own_id) = own_id {
                    trait_docs = Some((origin, own_id));
                }
            }

            if short == "DerefMut" {
                let target = self.deref_target(p, &of, &scope);
                scope.associated.extend(target.map(|t| ("Target".to_string(), t)));
            }

            from_trait = Some((rust_path(&public), args));
        }

        for item in own {
            if let ("assoc_type", t) = inner(item) {
                if let Some(t) = t.has("type").and_then(|t| self.ty(t, &scope).ok()) {
                    scope.associated.insert(name(item).into(), t);
                }
            }
        }

        let mut found: Vec<(&Json, Scope)> = own.iter().map(|i| (*i, scope.clone())).collect();

        if let Some((docs, id)) = &trait_docs {
            let Some(item) = docs.item(*id) else { return Ok(()) };
            let (_, about) = inner(item);
            let mut scope = Scope { docs: docs.clone(), types: HashMap::new(), ..scope };

            if let Some((_, args)) = &from_trait {
                scope.types = type_params(about).into_iter().map(|p| p.0).zip(args.iter().cloned()).collect();
            }

            for id in ids(about.get("items")) {
                let Some(item) = docs.item(id) else { continue };

                if !own.iter().any(|o| name(o) == name(item)) {
                    found.push((item, scope.clone()));
                }
            }
        }

        // `impl<K: Ord, V> BTreeMap<K, V>`: a call of its methods asks this of the `K`.
        let asked_of_all = if blanket { vec![] } else { bounds_of(imp) };
        let of_all: Vec<Vec<String>> = params
            .iter()
            .map(|param| {
                let bounds = asked_of_all.iter().filter(|(p, _)| p == param).flat_map(|(_, bounds)| bounds);
                bounds.filter_map(|b| self.asked_trait(&p.docs, param, &bound(b)?, true)).collect()
            })
            .collect();
        // The methods that ask the same are in one `impl`.
        let mut fns: Vec<(Vec<Vec<String>>, Vec<FnDef>)> = Vec::new();

        for (item, scope) in found {
            let n = name(item).to_string();
            let (kind, data) = inner(item);

            if !matches!(kind, "function" | "assoc_const") || !wanted(&n) {
                continue;
            }

            let earlier = taken.get(&n).map(|t| t.as_slice()).unwrap_or_default();
            // `From` can be there once for each type it converts from.
            let again = trait_id.is_some() && earlier.first().is_some_and(|e| e.0 == trait_id);
            // A bound that isn't seen here keeps a general impl of the same trait
            // away from this type, or Rust wouldn't allow both.
            let is_covered = |e: &(Option<Id>, RustTy)| e.1.covers(&of) && (e.0 != trait_id || of.covers(&e.1));
            let is_covered = earlier.iter().any(is_covered);

            if is_covered && !again {
                continue;
            }

            let key = numbered(&n, earlier.len());
            let first = format!("{}.{n}", p.name);
            let path = Path::Method(of.clone(), from_trait.clone(), n.clone());

            let made = match data.get("type").filter(|_| kind == "assoc_const") {
                Some(t) => self.ty(t, &scope).map(|t| self.value(&key, path, t)),
                None => self.signature(item, &key, path, &scope),
            };

            let (mut def, f) = match made {
                Ok(x) => x,
                Err(why) => {
                    self.refused.entry(first).or_insert(why);
                    continue;
                }
            };

            let one_of_many = trait_id.is_some() && def.receiver.is_none() && def.params.len() == 1;

            if again && one_of_many {
                self.crates.fns.get_mut(&first).map(|fs| fs.push(f));
                continue;
            }

            if is_covered {
                continue;
            }

            if one_of_many && from_trait.as_ref().is_some_and(|t| !t.1.is_empty()) {
                // The argument says which one is meant.
                def.generics.push("From".into());
                def.params = vec![self.param("from".into(), &RustTy::Param("From".into()))];
            }

            taken.entry(n).or_default().push((trait_id, of.clone()));
            self.refused.remove(&first);
            self.crates.fns.insert(format!("{}.{key}", p.name), vec![f]);

            let mut asked = of_all.clone();

            let by_method = self.asked_around(data, &scope);

            for (param, traits) in params.iter().zip(&mut asked) {
                traits.extend(by_method.iter().filter(|(p, _)| p == param).map(|(_, tr)| tr.clone()));
                traits.sort();
                traits.dedup();
            }

            match fns.iter_mut().find(|(a, _)| *a == asked) {
                Some((_, same)) => same.push(def),
                None => fns.push((asked, vec![def])),
            }
        }

        for (asked, fns) in fns {
            let bounds = params.iter().zip(asked);
            self.items.push(Stmt::Impl(ImplDef {
                trait_name: None,
                ty: written_type(&of),
                bounds: bounds
                    .map(|(p, traits)| Bound { param: p.clone(), traits, places: vec![], items: vec![] })
                    .collect(),
                items: vec![Stmt::Fns { rec: false, fns }],
                span: self.span.clone(),
            }));
        }

        Ok(())
    }

    /// The public path of another crate's item, if the program lists it.
    fn public_elsewhere(&mut self, declared: &[String]) -> Option<String> {
        if !self.lists(&declared[0]) && !self.seen_in.contains_key(&declared[0]) {
            return None;
        }

        let docs = self.docs(&declared[0]).ok()?;
        docs.find(declared).and_then(|id| docs.public(id)).map(String::from)
    }
}

/// The type parameters of an impl belong to each function made from it.
fn add_generics(def: &mut FnDef, f: &mut RustFn, of: &RustTy, bounds: &[(String, Vec<&Json>)]) {
    for (p, bounds) in bounds {
        if !f.params.iter().any(|t| t.mentions(p)) {
            continue;
        }

        def.generics.push(p.clone());

        // One in the type itself is what the value has: `String`.
        if !of.any(&|t| matches!(t, RustTy::Named(..)) && t.mentions(p)) {
            let text = text_as(bounds, f.ret.mentions(p));
            f.generics.push(Generic {
                name: p.clone(),
                text,
                is_free: bounds.is_empty(),
                function: None,
                is_array: false,
            });
        }
    }
}

/// Which types in the brackets of the type that an impl is for must have this trait too.
fn parameters_with(imp: &Json, tr: &str) -> Vec<bool> {
    let bounds = bounds_of(imp);
    let has = |t: &Json| {
        let own = t.get("type").and_then(|t| t.get("generic")).and_then(Json::str);
        let bounds = bounds.iter().find(|b| Some(b.0.as_str()) == own).map(|b| b.1.as_slice());
        bounds.unwrap_or_default().iter().filter_map(|b| bound(b)).any(|b| b.trait_ == tr)
    };
    let args = imp.get("for").and_then(|t| t.get("resolved_path")?.has("args")?.get("angle_bracketed")?.get("args"));
    let args = args.map(|a| a.items()).unwrap_or_default();
    args.iter().filter(|a| a.get("lifetime").is_none()).map(has).collect()
}

fn on_threads(imp: &Json) -> OnThreads {
    OnThreads {
        never: imp.get("is_negative").is_some_and(Json::is_true),
        send_if: parameters_with(imp, "Send"),
        sync_if: parameters_with(imp, "Sync"),
    }
}

/// The type parameters of an item that a call works out, with their bounds.
fn bounds_of(data: &Json) -> Vec<(String, Vec<&Json>)> {
    let all = data.get("generics");
    let list = |key: &str| all.and_then(|g| g.get(key)).map(|p| p.items()).unwrap_or_default();
    let mut out = Vec::new();

    for p in list("params") {
        let about = match p.get("kind").and_then(Json::only) {
            Some(("type", about)) => about,
            Some(("const", _)) => {
                out.push((name(p).to_string(), vec![]));
                continue;
            }
            _ => continue,
        };

        if about.get("is_synthetic").is_some_and(Json::is_true) {
            continue;
        }

        let own = name(p);
        let mut bounds: Vec<&Json> = about.get("bounds").map(|b| b.items()).unwrap_or_default().iter().collect();

        bounds.extend(asked_where(data, own));
        out.push((own.to_string(), bounds));
    }

    out
}

/// What a `where` of this item asks of the type parameter `own`.
fn asked_where<'j>(data: &'j Json, own: &str) -> Vec<&'j Json> {
    let is_own = |t: &Json| t.get("generic").and_then(Json::str) == Some(own);
    predicates(data).filter(|(t, _)| is_own(t)).flat_map(|(_, bounds)| bounds).collect()
}

/// Each type in the `where` of this item, with its bounds.
fn predicates(data: &Json) -> impl Iterator<Item = (&Json, &[Json])> {
    let all = data.get("generics").and_then(|g| g.get("where_predicates")).map(|p| p.items()).unwrap_or_default();
    let all = all.iter().filter_map(|w| w.get("bound_predicate"));
    all.filter_map(|w| Some((w.get("type")?, w.get("bounds")?.items())))
}

/// The name of a type parameter for what is in `own`, if all that a function
/// says about `own` is that a `for` can go over it, and if it uses the types that
/// come from that: `J::Item` or `J::IntoIter`.
fn items_of(own: &str, bounds: &[&Json], data: &Json) -> Option<String> {
    const ITERATORS: [&str; 4] = ["IntoIterator", "Iterator", "DoubleEndedIterator", "ExactSizeIterator"];

    let bounds: Vec<_> = bounds.iter().filter_map(|b| bound(b)).filter(|b| b.trait_ != "Sized").collect();
    let is_iterator = |b: &Bounded| ITERATORS.contains(&b.trait_.as_str()) && b.args.is_none();
    let is_used = || data.any(&|t| t.get("qualified_path").is_some_and(|p| is_part_of(p, own)));
    (!bounds.is_empty() && bounds.iter().all(is_iterator) && is_used()).then(|| format!("{own}Item"))
}

/// The type of all numbers in these types, if there is one and it is an integer.
fn only_integer(types: &[&Json]) -> Option<String> {
    fn numbers<'a>(t: &'a Json, out: &mut Vec<&'a str>) {
        match t {
            Json::Object(fields) => {
                for (key, value) in fields {
                    match value.str().filter(|_| key == "primitive") {
                        Some(n) if crate::lower::INTS.contains(&n) || matches!(n, "f32" | "f64") => out.push(n),
                        _ => numbers(value, out),
                    }
                }
            }
            Json::Array(all) => all.iter().for_each(|t| numbers(t, out)),
            _ => {}
        }
    }

    let mut found = Vec::new();
    types.iter().for_each(|t| numbers(t, &mut found));
    let one = *found.first()?;
    (!one.starts_with('f') && found.iter().all(|n| *n == one)).then(|| one.to_string())
}

/// Is this an `impl Trait for &mut Type`?
fn is_for_changing(imp: &Json) -> bool {
    let of = inner(imp).1.get("for").and_then(|t| t.get("borrowed_ref"));
    of.and_then(|t| t.get("is_mutable")).is_some_and(Json::is_true)
}

/// Is this `<own as Trait>::Name`?
fn is_part_of(path: &Json, own: &str) -> bool {
    path.get("self_type").and_then(|t| t.get("generic")).and_then(Json::str) == Some(own)
}

/// `J::Item: Debug`: what a function wants of the items of its `own`.
fn bounds_of_items<'a>(own: &str, data: &'a Json) -> Vec<&'a Json> {
    let all = data.get("generics").and_then(|g| g.get("where_predicates")).map(|p| p.items()).unwrap_or_default();
    let all = all.iter().filter_map(|w| w.get("bound_predicate"));
    let about = all.filter(|w| w.get("type").and_then(|t| t.get("qualified_path")).is_some_and(|p| is_part_of(p, own)));
    about.flat_map(|w| w.get("bounds").map(|b| b.items()).unwrap_or_default()).collect()
}

/// The lifetimes and type parameters in a type, `None` for a lifetime that is
/// left out. `true`: behind another borrow.
fn borrows(t: &Json, of_self: &[String]) -> Vec<(Option<String>, bool)> {
    fn walk(t: &Json, inside: bool, of_self: &[String], out: &mut Vec<(Option<String>, bool)>) {
        let mut found = |name: &str| out.push((Some(name).filter(|n| *n != "'_").map(String::from), inside));

        match t {
            Json::Array(items) => items.iter().for_each(|t| walk(t, inside, of_self, out)),
            Json::Object(fields) => {
                for (key, value) in fields {
                    match (key.as_str(), value) {
                        ("generic", Json::Str(name)) if name == "Self" => of_self.iter().for_each(|n| found(n)),
                        ("generic" | "lifetime" | "outlives", Json::Str(name)) => found(name),
                        _ => {}
                    }
                }

                for (key, value) in fields {
                    if key == "borrowed_ref" {
                        if matches!(value.get("lifetime"), None | Some(Json::Null)) {
                            out.push((None, inside));
                        } else if let Some(name) = value.get("lifetime").and_then(Json::str) {
                            out.push((Some(name).filter(|n| *n != "'_").map(String::from), inside));
                        }

                        value.get("type").into_iter().for_each(|t| walk(t, true, of_self, out));
                    } else {
                        walk(value, inside, of_self, out);
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(t, false, of_self, &mut out);
    out
}

/// The arguments that a result borrows from, as the signature says it. A
/// lifetime that is left out is the one of `self`, or the only one there is.
fn lends(inputs: &[Json], to: &Json, of_self: &[String]) -> Vec<(usize, bool)> {
    let args = inputs.iter().enumerate().filter_map(|(i, x)| Some((i, x.items().get(1)?)));
    let given: Vec<(usize, Option<String>, bool)> =
        args.flat_map(|(i, t)| borrows(t, of_self).into_iter().map(move |(n, inside)| (i, n, inside))).collect();
    let has_self = inputs.first().is_some_and(|x| x.items().first().and_then(Json::str) == Some("self"));
    let is_lifetime = |n: &Option<String>| n.as_ref().is_none_or(|n| n.starts_with('\''));
    let mut out = Vec::new();

    for (name, _) in borrows(to, of_self) {
        let is_from = |g: &&(usize, Option<String>, bool)| match &name {
            Some(n) => g.1.as_ref() == Some(n),
            None if has_self => g.0 == 0 && !g.2,
            None => is_lifetime(&g.1),
        };
        let from: Vec<_> = given.iter().filter(is_from).collect();

        if name.is_some() || has_self || from.len() == 1 {
            out.extend(from.iter().map(|g| (g.0, g.2)));
        }
    }

    out.sort_unstable();
    out.dedup();
    out
}

/// The arguments that can stay in what a `&mut` argument leads to: those with a lifetime
/// or a type parameter that is in there too, as in `put(&mut Sink<'a>, &'a str)`.
fn keeps(inputs: &[Json], of_self: &[String]) -> Vec<(usize, usize, bool)> {
    let args: Vec<_> = inputs.iter().filter_map(|x| x.items().get(1)).collect();
    let mut out = Vec::new();

    for (into, t) in args.iter().enumerate() {
        if !t.get("borrowed_ref").and_then(|r| r.get("is_mutable")).is_some_and(Json::is_true) {
            continue;
        }

        let has: Vec<_> = borrows(t, of_self).into_iter().filter(|b| b.1).filter_map(|b| b.0).collect();

        for (from, t) in args.iter().enumerate().filter(|(from, _)| *from != into) {
            let kept = borrows(t, of_self).into_iter().filter(|b| b.0.as_ref().is_some_and(|n| has.contains(n)));
            out.extend(kept.map(|b| (into, from, b.1)));
        }
    }

    out.sort_unstable();
    out.dedup();
    out
}

/// The arguments that have to be `Send` (`false`) and `Sync` (`true`).
fn to_threads(inputs: &[Json], generics: &[(String, Vec<&Json>)], docs: &Docs) -> Vec<(usize, bool)> {
    let mut out = Vec::new();

    for (i, t) in inputs.iter().enumerate().filter_map(|(i, input)| Some((i, input.items().get(1)?))) {
        let own = t.get("generic").and_then(Json::str);
        let bounds: Vec<&Json> = match t.get("impl_trait") {
            Some(bounds) => bounds.items().iter().collect(),
            None => generics.iter().find(|g| Some(g.0.as_str()) == own).map(|g| g.1.clone()).unwrap_or_default(),
        };

        for (tr, shared) in [("Send", false), ("Sync", true)] {
            if asks_std(&bounds, tr, docs) {
                out.push((i, shared));
            }
        }
    }

    out
}

/// Is this trait of Rust's library one of the bounds?
fn asks_std(bounds: &[&Json], tr: &str, docs: &Docs) -> bool {
    let is_std = |id| docs.declared(id).is_some_and(|d| STD.contains(&d.path[0].as_str()));
    bounds.iter().filter_map(|b| bound(b)).any(|b| b.trait_ == tr && b.id.is_some_and(is_std))
}

fn owned_generic(name: String) -> Generic {
    Generic { name, text: TextAs::Owned, is_free: false, function: None, is_array: false }
}

/// What is around the `dyn Trait` of a parameter, and how text is passed for it.
fn dyn_param(t: &Json) -> Option<(fn(Box<RustTy>) -> RustTy, TextAs)> {
    let is_dyn = |t: &Json| t.get("dyn_trait").is_some();

    if let Some(r) = t.get("borrowed_ref") {
        let mutable = r.get("is_mutable").is_some_and(Json::is_true);
        let around: fn(_) -> _ = if mutable { |t| RustTy::Ref(true, t) } else { |t| RustTy::Ref(false, t) };
        return r.get("type").is_some_and(is_dyn).then_some((around, TextAs::Borrowed));
    }

    let path = t.get("resolved_path")?;
    let boxed = path.get("path")?.str()?.ends_with("Box") && dyn_inside(path).is_some();
    boxed.then_some((RustTy::Box, TextAs::Owned))
}
/// The traits of the `dyn Trait` in a parameter.
fn dyn_traits(t: &Json) -> impl Iterator<Item = &Json> {
    let behind = t.get("borrowed_ref").and_then(|r| r.get("type")?.get("dyn_trait"));
    let of = behind.or_else(|| dyn_inside(t.get("resolved_path")?));
    of.and_then(|d| d.get("traits")).map(|t| t.items()).unwrap_or_default().iter()
}
/// The `dyn Trait` that is the first type in the brackets of a path.
fn dyn_inside(path: &Json) -> Option<&Json> {
    path.has("args")?.get("angle_bracketed")?.get("args")?.items().first()?.get("type")?.get("dyn_trait")
}

fn is_static(bounds: &[&Json]) -> bool {
    bounds.iter().any(|b| b.get("outlives").and_then(Json::str) == Some("'static"))
}

/// How text is passed for a type parameter with these bounds.
fn text_as(bounds: &[&Json], in_result: bool) -> TextAs {
    let forever = is_static(bounds);
    let modifier =
        |b: &&Json| b.get("trait_bound").and_then(|b| b.get("modifier")).and_then(Json::str) == Some("maybe");
    if bounds.iter().any(modifier) {
        TextAs::Unsized
    } else if forever || in_result {
        TextAs::Owned
    } else {
        TextAs::Borrowed
    }
}

/// The type parameters of an item, numbers included, and whether each keeps its
/// default. In `Either<A, B = A>`, `B` is as much a parameter as `A`, and so is the
/// `S` of an `enum Host<S = String>` that has one in a variant.
fn type_params(data: &Json) -> Vec<(String, bool)> {
    let params = data.get("generics").and_then(|g| g.get("params")).map(|p| p.items()).unwrap_or_default();
    params
        .iter()
        .filter_map(|p| {
            let (kind, about) = p.get("kind")?.only()?;
            (kind != "lifetime").then(|| (name(p).to_string(), keeps_default(about)))
        })
        .collect()
}
fn keeps_default(param: &Json) -> bool {
    param.has("default").is_some_and(|default| default.get("generic").is_none()) && param.get(SEEN).is_none()
}
/// Which of the type parameters that don't keep a default are numbers.
fn numbers_in(data: &Json) -> Vec<bool> {
    let params = data.get("generics").and_then(|g| g.get("params")).map(|p| p.items()).unwrap_or_default();
    let kinds = params.iter().filter_map(|p| p.get("kind")?.only());
    let kinds = kinds.filter(|(kind, about)| *kind != "lifetime" && !keeps_default(about));
    kinds.map(|(kind, _)| kind == "const").collect()
}
fn lifetimes(data: &Json) -> usize {
    let params = data.get("generics").and_then(|g| g.get("params")).map(|p| p.items()).unwrap_or_default();
    params.iter().filter(|p| p.get("kind").is_some_and(|k| k.get("lifetime").is_some())).count()
}

/// What the parameters in `made` are, where it is the type `given`.
fn learn(made: &RustTy, given: &RustTy, types: &mut HashMap<String, RustTy>) {
    if let RustTy::Param(p) = made {
        types.insert(p.clone(), given.clone());
    }

    for (made, given) in made.parts().into_iter().zip(given.parts()) {
        learn(made, given, types);
    }
}

/// Is this `impl … for Type`, and not `for &Type`?
fn is_for_the_type(imp: &Json, ty: Id) -> bool {
    imp.get("for").and_then(|f| f.get("resolved_path")).and_then(|p| p.get("id")).and_then(id) == Some(ty)
}

/// Does it have fields that only its crate can see?
fn has_hidden(fields: &Json) -> bool {
    fields.get("has_stripped_fields").is_some_and(Json::is_true)
}

fn is_non_exhaustive(item: &Json) -> bool {
    let attributes = item.get("attrs").map(|a| a.items()).unwrap_or_default();
    attributes.iter().any(|a| a.str() == Some("non_exhaustive"))
}

fn bound(b: &Json) -> Option<Bounded<'_>> {
    // Those of a `dyn` have no more around them.
    let tr = b.get("trait_bound").unwrap_or(b).get("trait")?;
    let path = tr.get("path")?.str()?;
    let trait_ = path.rsplit("::").next().unwrap_or(path).to_string();
    Some(Bounded { trait_, id: tr.get("id").and_then(id), args: tr.has("args") })
}

/// Is there a type in the brackets of this trait, as in `From<T>`? Not if it is `own`.
fn has_type_args(asked: &Bounded, own: &str) -> bool {
    let args = asked.args.and_then(|a| a.get("angle_bracketed")?.get("args")).map(|a| a.items()).unwrap_or_default();
    let is_own = |a: &Json| a.get("type").and_then(|t| t.get("generic")).and_then(Json::str) == Some(own);
    args.iter().any(|a| a.get("lifetime").is_none() && !is_own(a))
}

/// The `T` of `Into<T>`, if that is all there is in the brackets.
pub fn only_type_arg(args: Option<&Json>) -> Option<&Json> {
    let args = args?.get("angle_bracketed")?.get("args")?.items();
    let mut args = args.iter().filter(|a| a.get("lifetime").is_none());
    let first = args.next()?.get("type")?;
    args.next().is_none().then_some(first)
}

/// Is there more than lifetimes in the brackets of this path?
fn has_types(args: Option<&Json>) -> bool {
    let args = args.and_then(|a| a.get("angle_bracketed")?.get("args")).map(|a| a.items()).unwrap_or_default();
    args.iter().any(|a| a.get("lifetime").is_none())
}

/// `asked Rust.serde.Serialize` for `serde::Serialize`.
fn asked_name(path: &str) -> String {
    format!("{ASKED}Rust.{}", path.replace("::", "."))
}

/// What the `impl` of a trait is for. A borrow has what the value has. `params` are
/// the traits that the type parameters of the impl need.
fn having(t: &Json, params: &HashMap<String, Vec<String>>, docs: &Docs) -> Having {
    let any = Having::With(vec![]);
    let Some((kind, about)) = t.only() else { return any };
    let one = |t: Option<&Json>| t.map_or(any.clone(), |t| having(t, params, docs));

    match kind {
        "generic" => Having::With(about.str().and_then(|p| params.get(p)).cloned().unwrap_or_default()),
        "borrowed_ref" => one(about.get("type")),
        "slice" => Having::Type("Vector".into(), vec![one(Some(about))]),
        // An empty list is passed as a Vec too.
        "array" if about.get("len").and_then(Json::str) == Some("0") => Having::Type(kind.into(), vec![]),
        "array" => Having::Type("Vector".into(), vec![one(about.get("type"))]),
        "tuple" => {
            let items: Vec<Having> = about.items().iter().map(|t| one(Some(t))).collect();
            Having::Type(format!("({})", items.len()), items)
        }
        "primitive" => {
            let name = about.str().unwrap_or_default();
            Having::Type(if name == "str" { "String" } else { name }.into(), vec![])
        }
        "resolved_path" => {
            let declared = about.get("id").and_then(id).and_then(|id| docs.declared(id));
            // The crate can `use` it by another name.
            let name = declared.and_then(|d| d.path.last()).map_or("", |n| n.as_str());

            // Any type can be behind another name, but not behind Rust's `NonZeroU8` and `AtomicU8`.
            let is_open = |d: &Declared| {
                let is_number = name.starts_with("NonZero") || name.starts_with("Atomic");
                d.kind == "type_alias" && !(is_number && STD.contains(&d.path[0].as_str()))
            };

            if declared.is_none_or(is_open) {
                return any;
            }

            let own = OWN_TYPES.iter().find(|t| t.0 == name).map_or(name, |t| t.1);
            let args = about.has("args").and_then(|a| a.get("angle_bracketed")?.get("args"));
            let args = args.map(|a| a.items()).unwrap_or_default().iter().filter_map(|a| a.get("type"));
            Having::Type(own.into(), args.map(|t| one(Some(t))).collect())
        }
        // No value of Nozomi's own is one of these.
        "dyn_trait" | "function_pointer" | "raw_pointer" => Having::Type(kind.into(), vec![]),
        _ => any,
    }
}

/// Do only ranges have this trait? Then a parameter with it is a range.
fn only_ranges(docs: &Docs, id: Id) -> bool {
    let Some(item) = docs.item(id) else { return false };
    let implementations = ids(inner(item).1.get("implementations"));
    !implementations.is_empty()
        && implementations.iter().all(|i| {
            let of = docs.item(*i).and_then(|i| inner(i).1.get("for")?.get("resolved_path")?.get("path")?.str());
            of.is_some_and(|p| p.rsplit("::").next().unwrap_or(p).starts_with("Range"))
        })
}

/// A Rust type as the checker sees it: borrows and boxes don't show.
pub fn written_type(t: &RustTy) -> Type {
    let path = |name: &str, args: Vec<Type>| Type::Path { segments: vec![name.to_string()], args };

    match t {
        RustTy::Unit => Type::Tuple(vec![]),
        RustTy::Prim(p) | RustTy::Param(p) | RustTy::Number(p) => path(p, vec![]),
        RustTy::Text(_) => path("String", vec![]),
        RustTy::Vec(t) | RustTy::Slice(t) | RustTy::Array(t, _) | RustTy::Iter(t) => {
            path("Vector", vec![written_type(t)])
        }
        RustTy::Option(t) => Type::Option(Box::new(written_type(t))),
        RustTy::Result(a, b) => path("Result", vec![written_type(a), written_type(b)]),
        RustTy::Tuple(ts) => Type::Tuple(ts.iter().map(written_type).collect()),
        RustTy::Box(t) | RustTy::Impl(t) => written_type(t),
        RustTy::Ref(mutable, t) => Type::Ref { mutable: *mutable, inner: Box::new(written_type(t)) },
        RustTy::Set(n, t) => path(n, vec![written_type(t)]),
        RustTy::Map(k, v) => path("Map", vec![written_type(k), written_type(v)]),
        RustTy::Range(t) | RustTy::AnyRange(t) => path("Range", vec![written_type(t)]),
        RustTy::Fn(ps, r, _) if ps.is_empty() => {
            Type::Fn { params: vec![Type::Tuple(vec![])], ret: Box::new(written_type(r)) }
        }
        RustTy::Fn(ps, r, _) => {
            Type::Fn { params: ps.iter().map(written_type).collect(), ret: Box::new(written_type(r)) }
        }
        RustTy::Error => path("Error", vec![]),
        RustTy::Named(n, args) => path(n, args.iter().map(written_type).collect()),
        RustTy::Twin(Ty::Named(n, _)) => path(n, vec![]),
        RustTy::Assoc(name, args) => path(name, args.iter().map(written_type).collect()),
        RustTy::Core(_) | RustTy::Twin(_) => Type::Infer,
    }
}

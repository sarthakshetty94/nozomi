//! One crate as `rustdoc` describes it: its items by number, and the public
//! path of each.

use crate::json::{parse, Json};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

pub type Id = u64;

/// The newest version of `rustdoc`'s JSON that the tests passed with.
const NEWEST_FORMAT: f64 = 61.0;

/// Marks a type parameter whose values a program can see, in a field or a variant.
pub const SEEN: &str = "is_seen";

/// Goes up when `slim` writes something else, so that what older versions wrote isn't used.
pub const SLIM_VERSION: u32 = 3;
/// What `slim` adds to the JSON.
const HIDES_IMPLS: &str = "hides_impls";

pub struct Docs {
    pub name: String,
    /// `rustdoc` leaves out what has `#[doc(hidden)]`, so there can be more impls than it
    /// says. It counts as one that hides some if nobody looked.
    pub hides_impls: bool,
    /// The version of the JSON, if it is newer than any that Nozomi knows.
    pub newer_format: Option<f64>,
    index: HashMap<Id, Json>,
    /// Where each item was declared, those of other crates included.
    declared: HashMap<Id, Declared>,
    /// The shortest public path of each item: `regex::Regex`.
    public: HashMap<Id, String>,
    /// The impls of operators, with the operator's key.
    pub operators: Vec<(Id, &'static str)>,
    /// The items at each public path.
    at: HashMap<String, Vec<Id>>,
    /// `pub use clap_builder::*`: a path, and the module of another crate that is
    /// seen there.
    pub whole: Vec<(String, String)>,
}

pub struct Declared {
    /// `["core", "str", "traits", "FromStr"]`
    pub path: Vec<String>,
    pub kind: String,
    /// Is it an item of this crate?
    pub own: bool,
}

/// What an item is, and the rest `rustdoc` says about it.
pub fn inner(item: &Json) -> (&str, &Json) {
    item.get("inner").and_then(Json::only).unwrap_or(("", &Json::Null))
}
pub fn name(item: &Json) -> &str {
    item.get("name").and_then(Json::str).unwrap_or("")
}
pub fn id(x: &Json) -> Option<Id> {
    x.number().map(|n| n as Id)
}
pub fn ids(list: Option<&Json>) -> Vec<Id> {
    list.map(|l| l.items().iter().filter_map(id).collect()).unwrap_or_default()
}

/// Why Nozomi can't read what `rustdoc` wrote.
pub fn unknown_format() -> String {
    let version = super::cargo::rust().map(|r| r.version).unwrap_or_default();
    format!("Nozomi doesn't know the JSON that `rustdoc` writes in `{version}`: try an older Rust")
}

/// `rustdoc`'s JSON without what the compiler never reads, such as the
/// comments: a tenth of it or less.
pub fn slim(text: &str) -> Option<String> {
    let mut out = Vec::new();

    for (key, value) in parse(text)?.fields() {
        match key.as_str() {
            "index" => {
                out.push((HIDES_IMPLS.into(), Json::Bool(hides_impls(&value))));
                let items = value.fields().into_iter().filter(|(_, item)| is_useful(item));
                let keep = |item: Json| {
                    let kept = |f: &(String, Json)| matches!(f.0.as_str(), "name" | "inner" | "attrs");
                    Json::Object(item.fields().into_iter().filter(kept).collect())
                };
                out.push((key, Json::Object(items.map(|(id, item)| (id, keep(item))).collect())));
            }
            "root" | "paths" | "format_version" => out.push((key, value)),
            _ => {}
        }
    }

    let mut slim = String::new();
    Json::Object(out).write(&mut slim);
    Some(slim)
}

/// Does the source of these items hide an `impl`?
fn hides_impls(index: &Json) -> bool {
    let Json::Object(items) = index else { return true };
    let file = |item: &Json| Path::new(item.has("span")?.get("filename")?.str()?).parent().map(Path::to_path_buf);
    let folders: HashSet<PathBuf> = items.iter().filter_map(|(_, item)| file(item)).collect();
    let files = folders.iter().flat_map(|f| std::fs::read_dir(f).into_iter().flatten().flatten()).map(|f| f.path());
    let mut files = files.filter(|f| f.extension().is_some_and(|e| e == "rs"));
    files.any(|f| std::fs::read_to_string(f).map_or(true, |code| hides_impl(&code)))
}

fn hides_impl(code: &str) -> bool {
    fn behind(attribute: &str) -> &str {
        attribute.split_once(']').map_or("", |parts| parts.1.trim_start())
    }

    code.split("doc(hidden)").skip(1).any(|after| {
        let mut rest = behind(after);

        while rest.starts_with("#[") {
            rest = behind(rest);
        }

        // `serde` hides those for longer tuples, which the checker leaves open.
        let is_impl = rest.starts_with("impl") || rest.starts_with("unsafe impl");
        is_impl && !rest.split('{').next().unwrap_or_default().contains(" for (")
    })
}

fn is_useful(item: &Json) -> bool {
    // Only a nightly compiler has the unstable parts of `std`.
    let level = item.has("stability").and_then(|s| s.get("level"));
    // One function for each instruction of every processor.
    let file = item.has("span").and_then(|s| s.get("filename")).and_then(Json::str).unwrap_or("");
    let (kind, data) = inner(item);
    let flag = |key: &str| data.get(key).is_some_and(Json::is_true);
    level.and_then(Json::str) != Some("unstable")
        && !file.contains("/stdarch/")
        && !(kind == "impl" && (flag("is_synthetic") || flag("is_negative")) && !is_about_threads(data))
}
/// `rustdoc` works out itself for which types these are.
fn is_about_threads(imp: &Json) -> bool {
    let path = imp.has("trait").and_then(|t| t.get("path")).and_then(Json::str).unwrap_or("");
    matches!(path.rsplit("::").next(), Some("Send" | "Sync"))
}

impl Docs {
    /// `name` is what the program calls the crate.
    pub fn read(name: &str, text: &str) -> Option<Docs> {
        let (mut root, mut newer_format) = (None, None);
        let (mut index, mut declared) = (HashMap::new(), HashMap::new());
        let mut hides_impls = true;

        for (key, value) in parse(text)?.fields() {
            let numbered = |v: Json| v.fields().into_iter().filter_map(|(k, v)| Some((k.parse::<Id>().ok()?, v)));

            match key.as_str() {
                "root" => root = id(&value),
                HIDES_IMPLS => hides_impls = value.is_true(),
                "format_version" => newer_format = value.number().filter(|n| *n > NEWEST_FORMAT),
                "index" => index = numbered(value).collect(),
                "paths" => {
                    for (id, p) in numbered(value) {
                        let path = p.get("path")?.items().iter().filter_map(|s| s.str().map(String::from)).collect();
                        let kind = p.get("kind")?.str()?.to_string();
                        declared.insert(id, Declared { path, kind, own: p.get("crate_id")?.number()? == 0.0 });
                    }
                }
                _ => {}
            }
        }

        let (public, at, operators) = (HashMap::new(), HashMap::new(), Vec::new());
        let mut docs = Docs {
            name: name.into(),
            hides_impls,
            newer_format,
            index,
            declared,
            public,
            operators,
            at,
            whole: Vec::new(),
        };
        docs.mark_seen();
        docs.find_paths(root?);
        docs.operators = docs.find_operators();
        Some(docs)
    }

    fn mark_seen(&mut self) {
        let seen: Vec<(Id, String)> = self.index.iter().flat_map(|(id, item)| self.seen_in(*id, item)).collect();

        for (id, param) in seen {
            let item = self.index.get_mut(&id).and_then(|item| item.at_mut(&["inner"])?.only_mut());
            let params = item.and_then(|data| data.at_mut(&["generics", "params"]));

            if let Some(Json::Array(params)) = params {
                for p in params.iter_mut().filter(|p| name(p) == param) {
                    if let Some(Json::Object(about)) = p.at_mut(&["kind", "type"]) {
                        about.push((SEEN.into(), Json::Bool(true)));
                    }
                }
            }
        }
    }
    /// The type parameters with a default that a field or a variant of this type has.
    fn seen_in(&self, of: Id, item: &Json) -> Vec<(Id, String)> {
        let (kind, data) = inner(item);

        if !matches!(kind, "struct" | "enum") {
            return vec![];
        }

        let params = data.get("generics").and_then(|g| g.get("params")).map(|p| p.items()).unwrap_or_default();
        let has_default = |p: &&Json| {
            let about = p.get("kind").and_then(|k| k.get("type"));
            about.is_some_and(|t| t.has("default").is_some())
        };
        let params: Vec<&str> = params.iter().filter(has_default).map(name).collect();

        if params.is_empty() {
            return vec![];
        }

        let fields = |shape: Option<&Json>| -> Vec<Id> {
            let plain = |k: &Json| k.get("plain").or(k.get("struct")).map(|s| ids(s.get("fields")));
            shape.map(|k| plain(k).unwrap_or_else(|| ids(k.get("tuple")))).unwrap_or_default()
        };
        let variants = ids(data.get("variants")).into_iter().filter_map(|v| self.index.get(&v));
        let mut all = fields(data.get("kind"));
        all.extend(variants.flat_map(|v| fields(inner(v).1.get("kind"))));
        let types: Vec<&Json> = all.iter().filter_map(|f| Some(inner(self.index.get(f)?).1)).collect();
        let is_seen = |p: &&str| {
            let is_it = |t: &Json| t.get("generic").and_then(Json::str) == Some(p);
            types.iter().any(|t| t.any(&is_it))
        };
        params.into_iter().filter(is_seen).map(|p| (of, p.to_string())).collect()
    }

    fn find_paths(&mut self, root: Id) {
        let mut modules = VecDeque::from([(root, self.name.clone())]);
        let mut seen = HashSet::new();

        while let Some((module, path)) = modules.pop_front() {
            if !seen.insert((module, path.clone())) || path.matches("::").count() > 8 {
                continue;
            }

            let Some(item) = self.index.get(&module) else { continue };

            for child in ids(inner(item).1.get("items")) {
                let Some(item) = self.index.get(&child) else { continue };
                let (kind, data) = inner(item);

                let (target, short) = if kind == "use" {
                    let Some(target) = data.has("id").and_then(id) else { continue };

                    if data.get("is_glob").is_some_and(Json::is_true) {
                        if let Some(other) = self.declared.get(&target).filter(|d| !d.own && d.kind == "module") {
                            self.whole.push((path.clone(), other.path.join("::")));
                        }

                        modules.push_back((target, path.clone()));
                        continue;
                    }

                    (target, data.get("name").and_then(Json::str).unwrap_or(""))
                } else {
                    (child, name(item))
                };

                let full = format!("{path}::{short}");

                if self.index.get(&target).is_some_and(|t| inner(t).0 == "module") {
                    modules.push_back((target, full.clone()));
                }

                if let Some(other) = self.declared.get(&target).filter(|d| !d.own && d.kind == "module") {
                    self.whole.push((full.clone(), other.path.join("::")));
                }

                self.public.entry(target).or_insert(full.clone());
                self.at.entry(full).or_default().push(target);
            }
        }
    }

    pub fn item(&self, id: Id) -> Option<&Json> {
        self.index.get(&id)
    }
    pub fn declared(&self, id: Id) -> Option<&Declared> {
        self.declared.get(&id)
    }
    pub fn public(&self, id: Id) -> Option<&str> {
        self.public.get(&id).map(|p| p.as_str())
    }
    /// The items called `path`, as in `regex::Regex`.
    pub fn at(&self, path: &str) -> &[Id] {
        self.at.get(path).map(|v| v.as_slice()).unwrap_or_default()
    }
    /// The one that a program can name, if there are a macro and something else.
    pub fn first_at(&self, path: &str) -> Option<Id> {
        let ids = self.at(path);
        ids.iter().find(|id| self.kind(**id) != "macro").or(ids.first()).copied()
    }
    pub fn kind(&self, id: Id) -> &str {
        self.declared(id).map(|d| d.kind.as_str()).unwrap_or("")
    }
    /// What `items` or a module directly in this one is called like.
    pub fn names_in(&self, path: &str) -> impl Iterator<Item = &str> {
        let prefix = format!("{path}::");
        self.at.keys().filter_map(move |p| p.strip_prefix(&prefix)).filter(|n| !n.contains("::"))
    }
    /// The impls of `From` and `Into`: what is made into what, and the impl.
    pub fn conversions(&self) -> impl Iterator<Item = (&Json, &Json, &Json)> {
        let all = self.index.values().map(inner).filter(|(kind, _)| *kind == "impl");

        all.filter_map(|(_, imp)| {
            // Each type has the `impl<T> From<T> for T` of Rust's library.
            let tr = imp.has("trait").filter(|_| imp.has("blanket_impl").is_none())?;
            let path = &self.declared(tr.get("id").and_then(id)?)?.path;
            let (of, arg) = (imp.get("for")?, super::import::only_type_arg(tr.has("args"))?);

            match (path.get(1)?.as_str(), path.last()?.as_str()) {
                ("convert", "From") => Some((arg, of, imp)),
                ("convert", "Into") => Some((of, arg, imp)),
                _ => None,
            }
        })
    }
    fn find_operators(&self) -> Vec<(Id, &'static str)> {
        let key = |item: &Json| {
            let tr = inner(item).1.has("trait")?;
            let declared = self.declared(tr.get("id").and_then(id)?)?;
            let is_std = matches!(&declared.path[..], [krate, ops, ..] if krate == "core" && ops == "ops");
            super::OPERATORS.iter().find(|o| is_std && declared.path.last().is_some_and(|n| n == o.0)).map(|o| o.1)
        };
        let impls = self.index.iter().filter(|(_, item)| inner(item).0 == "impl");
        let mut out: Vec<_> = impls.filter_map(|(id, item)| Some((*id, key(item)?))).collect();
        out.sort();
        out
    }
    /// A public name here for an item declared in another crate.
    pub fn reexport(&self, path: &[String]) -> Option<&str> {
        self.declared.iter().find_map(|(id, d)| (d.path == path).then(|| self.public(*id)).flatten())
    }
    /// The item of this crate that was declared at `path`.
    pub fn find(&self, path: &[String]) -> Option<Id> {
        self.declared.iter().find(|(_, d)| d.own && d.path == path).map(|(id, _)| *id)
    }
}

#[test]
fn a_hidden_impl_is_found() {
    assert!(hides_impl("#[doc(hidden)]\nimpl Place for u8 {}"));
    assert!(hides_impl("#[doc(hidden)]\n#[cfg(unix)]\nunsafe impl Place for u8 {}"));
    assert!(!hides_impl("#[doc(hidden)]\npub mod parts;\nimpl Place for u8 {}"));
    assert!(!hides_impl("impl Place for u8 {}"));
    assert!(!hides_impl("#[doc(hidden)]\nimpl<$($t: Place),+> Place for ($($t,)+) {}"));
}

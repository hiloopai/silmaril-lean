//! Reading lean4export 3.1 NDJSON (as the toolchain's `leanexport` writes it) into arenas.
//!
//! Format: <https://github.com/leanprover/lean4export/blob/master/format_ndjson.md>.
//! Binder names and binder info become [`Aliases`], returned beside the canonical arenas.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde_json::Value as Json;

use crate::arena::{Arena, ArenaError, Decl, DeclKind, Level, Link, MAX_LEVEL_DEPTH, Name, Ref};
use crate::builder::ArenaBuilder;

/// Binder names and info, by arena CID and row. Never part of canonical rows.
pub type Aliases = BTreeMap<Link, BTreeMap<Ref, Binder>>;

/// A binder's source name (dotted, numeric components included) and info.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    /// For example `a` or `a._@._internal._hyg.0`.
    pub name: String,
    /// `default`, `implicit`, `strictImplicit` or `instImplicit`.
    pub info: String,
}

/// One exported theorem as arenas.
#[derive(Clone, Debug)]
pub struct TheoremImport {
    /// The theorem's name.
    pub name: Name,
    /// Its universe parameters as declared.
    pub level_params: Vec<String>,
    /// The sentence arena: the theorem's type.
    pub sentence: Arena,
    /// The proof arena: the theorem's value.
    pub proof: Arena,
    /// Axiom-kind declaration arenas reachable from the sentence and proof, by CID.
    pub axioms: BTreeMap<Link, Arena>,
    /// Theorem-kind declaration arenas (lemmas used as assumptions) reachable, by CID.
    pub lemmas: BTreeMap<Link, Arena>,
    /// Binder aliases of every arena above.
    pub aliases: Aliases,
}

impl TheoremImport {
    /// Every arena of this import (sentence, proof, axioms, lemmas) by CID.
    pub fn arenas(&self) -> BTreeMap<Link, Arena> {
        let mut all: BTreeMap<Link, Arena> = self.axioms.clone();
        all.extend(self.lemmas.clone());
        all.insert(self.sentence.cid(), self.sentence.clone());
        all.insert(self.proof.cid(), self.proof.clone());
        all
    }
}

enum NameEntry {
    Anon,
    Str(u32, String),
    Num(u32, u64),
}

enum LevelEntry {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

enum ExprEntry {
    BVar(u64),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32, u32, String),
    Pi(u32, u32, u32, String),
    Unsupported(&'static str),
}

struct DeclEntry {
    /// `axiom`, `thm`, or the unsupported kind.
    kind: &'static str,
    name: u32,
    level_params: Vec<u32>,
    ty: u32,
    value: Option<u32>,
}

/// A parsed export: names, levels, expressions and declarations by index.
pub struct Export {
    names: Vec<NameEntry>,
    levels: Vec<LevelEntry>,
    exprs: Vec<ExprEntry>,
    decls: Vec<DeclEntry>,
    by_name: BTreeMap<String, usize>,
}

impl fmt::Debug for Export {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Export")
            .field("names", &self.names.len())
            .field("levels", &self.levels.len())
            .field("exprs", &self.exprs.len())
            .field("decls", &self.decls.len())
            .finish()
    }
}

impl Export {
    /// Parse NDJSON text. Indices must be dense and refer only to earlier items.
    pub fn parse(text: &str) -> Result<Export, ExportError> {
        let mut export = Export {
            names: vec![NameEntry::Anon],
            levels: vec![LevelEntry::Zero],
            exprs: Vec::new(),
            decls: Vec::new(),
            by_name: BTreeMap::new(),
        };
        for (number, line) in text.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            let json: Json = serde_json::from_str(line).map_err(|source| ExportError::Json {
                line: number + 1,
                source,
            })?;
            export.line(&json).map_err(|message| ExportError::Format {
                line: number + 1,
                message,
            })?;
        }
        Ok(export)
    }

    /// The dotted names of the exported theorems, in export order.
    pub fn theorems(&self) -> Vec<String> {
        self.decls
            .iter()
            .filter(|d| d.kind == "thm")
            .map(|d| self.dotted(d.name))
            .collect()
    }

    /// Import the theorem named `dotted`.
    pub fn import_theorem(&self, dotted: &str) -> Result<TheoremImport, ImportError> {
        let index = *self
            .by_name
            .get(dotted)
            .ok_or_else(|| ImportError::NoSuchTheorem {
                name: dotted.to_owned(),
            })?;
        let decl = &self.decls[index];
        let (Some(value), "thm") = (decl.value, decl.kind) else {
            return Err(ImportError::NotATheorem {
                name: dotted.to_owned(),
            });
        };
        let mut importer = Importer {
            export: self,
            decls: BTreeMap::new(),
            in_progress: BTreeSet::new(),
            aliases: Aliases::new(),
        };
        let sentence = importer.term(decl.ty, None)?;
        let proof = importer.term(value, None)?;
        let mut axioms = BTreeMap::new();
        let mut lemmas = BTreeMap::new();
        let mut pending: Vec<Link> = sentence
            .imports()
            .iter()
            .chain(proof.imports())
            .copied()
            .collect();
        while let Some(cid) = pending.pop() {
            if axioms.contains_key(&cid) || lemmas.contains_key(&cid) {
                continue;
            }
            let arena = importer
                .decls
                .values()
                .find(|(c, _)| *c == cid)
                .map(|(_, arena)| arena.clone())
                .expect("imports were built by this importer");
            pending.extend(arena.imports().iter().copied());
            match arena.decl().map(|d| d.kind) {
                Some(DeclKind::Theorem) => lemmas.insert(cid, arena),
                _ => axioms.insert(cid, arena),
            };
        }
        let mut aliases = importer.aliases;
        let keep: BTreeSet<Link> = axioms
            .keys()
            .chain(lemmas.keys())
            .copied()
            .chain([sentence.cid(), proof.cid()])
            .collect();
        aliases.retain(|cid, _| keep.contains(cid));
        Ok(TheoremImport {
            name: self.decl_name(decl.name)?,
            level_params: self.level_params(&decl.level_params)?,
            sentence,
            proof,
            axioms,
            lemmas,
            aliases,
        })
    }

    /// Declaration arenas of every exported axiom (a theory's primitives), by CID, with the
    /// binder aliases of their types.
    pub fn import_axioms(&self) -> Result<(BTreeMap<Link, Arena>, Aliases), ImportError> {
        let mut importer = Importer {
            export: self,
            decls: BTreeMap::new(),
            in_progress: BTreeSet::new(),
            aliases: Aliases::new(),
        };
        for decl in self.decls.iter().filter(|d| d.kind == "axiom") {
            importer.decl_arena(decl.name)?;
        }
        let axioms: BTreeMap<Link, Arena> = importer.decls.into_values().collect();
        let mut aliases = importer.aliases;
        aliases.retain(|cid, _| axioms.contains_key(cid));
        Ok((axioms, aliases))
    }

    /// Import every exported theorem, in export order.
    pub fn import_all(&self) -> Result<Vec<TheoremImport>, ImportError> {
        self.theorems()
            .iter()
            .map(|name| self.import_theorem(name))
            .collect()
    }

    fn line(&mut self, json: &Json) -> Result<(), String> {
        let object = json.as_object().ok_or("not a JSON object")?;
        let uint = |value: Option<&Json>, what: &str| -> Result<u64, String> {
            value
                .and_then(Json::as_u64)
                .ok_or_else(|| format!("{what} is not a natural number"))
        };
        let index = |value: Option<&Json>, what: &str, below: usize| -> Result<u32, String> {
            let n = uint(value, what)?;
            if n >= below as u64 {
                return Err(format!("{what} {n} does not refer to an earlier item"));
            }
            Ok(n as u32)
        };
        let indices =
            |value: Option<&Json>, what: &str, below: usize| -> Result<Vec<u32>, String> {
                value
                    .and_then(Json::as_array)
                    .ok_or_else(|| format!("{what} is not an array"))?
                    .iter()
                    .map(|item| index(Some(item), what, below))
                    .collect()
            };
        if object.contains_key("meta") {
            let version = json
                .pointer("/meta/format/version")
                .and_then(Json::as_str)
                .ok_or("meta has no format version")?;
            if !version.starts_with("3.1.") {
                return Err(format!("unsupported export format version {version}"));
            }
            return Ok(());
        }
        if let Some(assigned) = object.get("in") {
            let expected = self.names.len() as u64;
            if uint(Some(assigned), "in")? != expected {
                return Err(format!("name index is not {expected}"));
            }
            let names = self.names.len();
            let entry = if let Some(s) = object.get("str") {
                let text = s
                    .get("str")
                    .and_then(Json::as_str)
                    .ok_or("str.str is not a string")?;
                NameEntry::Str(index(s.get("pre"), "str.pre", names)?, text.to_owned())
            } else if let Some(n) = object.get("num") {
                NameEntry::Num(
                    index(n.get("pre"), "num.pre", names)?,
                    uint(n.get("i"), "num.i")?,
                )
            } else {
                return Err("a name is neither str nor num".into());
            };
            self.names.push(entry);
            return Ok(());
        }
        if let Some(assigned) = object.get("il") {
            let expected = self.levels.len() as u64;
            if uint(Some(assigned), "il")? != expected {
                return Err(format!("level index is not {expected}"));
            }
            let (levels, names) = (self.levels.len(), self.names.len());
            let pair = |key: &str| -> Result<(u32, u32), String> {
                let items = indices(object.get(key), key, levels)?;
                match items[..] {
                    [a, b] => Ok((a, b)),
                    _ => Err(format!("{key} does not have two levels")),
                }
            };
            let entry = if object.contains_key("succ") {
                LevelEntry::Succ(index(object.get("succ"), "succ", levels)?)
            } else if object.contains_key("max") {
                let (a, b) = pair("max")?;
                LevelEntry::Max(a, b)
            } else if object.contains_key("imax") {
                let (a, b) = pair("imax")?;
                LevelEntry::IMax(a, b)
            } else if object.contains_key("param") {
                LevelEntry::Param(index(object.get("param"), "param", names)?)
            } else {
                return Err("unknown level kind".into());
            };
            self.levels.push(entry);
            return Ok(());
        }
        if let Some(assigned) = object.get("ie") {
            let expected = self.exprs.len() as u64;
            if uint(Some(assigned), "ie")? != expected {
                return Err(format!("expression index is not {expected}"));
            }
            let (exprs, levels, names) = (self.exprs.len(), self.levels.len(), self.names.len());
            let kind = object
                .keys()
                .find(|k| k.as_str() != "ie")
                .ok_or("an expression has no kind")?
                .as_str();
            let body = &object[kind];
            let entry = match kind {
                "bvar" => ExprEntry::BVar(uint(Some(body), "bvar")?),
                "sort" => ExprEntry::Sort(index(Some(body), "sort", levels)?),
                "const" => ExprEntry::Const(
                    index(body.get("name"), "const.name", names)?,
                    indices(body.get("us"), "const.us", levels)?,
                ),
                "app" => ExprEntry::App(
                    index(body.get("fn"), "app.fn", exprs)?,
                    index(body.get("arg"), "app.arg", exprs)?,
                ),
                "lam" | "forallE" => {
                    let name = index(body.get("name"), "binder name", names)?;
                    let ty = index(body.get("type"), "binder type", exprs)?;
                    let inner = index(body.get("body"), "binder body", exprs)?;
                    let info = body
                        .get("binderInfo")
                        .and_then(Json::as_str)
                        .filter(|i| {
                            ["default", "implicit", "strictImplicit", "instImplicit"].contains(i)
                        })
                        .ok_or("binderInfo is not a binder info")?
                        .to_owned();
                    if kind == "lam" {
                        ExprEntry::Lam(name, ty, inner, info)
                    } else {
                        ExprEntry::Pi(name, ty, inner, info)
                    }
                }
                "letE" => ExprEntry::Unsupported("let"),
                "proj" => ExprEntry::Unsupported("proj"),
                "natVal" | "strVal" => ExprEntry::Unsupported("lit"),
                "mdata" => ExprEntry::Unsupported("mdata"),
                "fvar" => ExprEntry::Unsupported("fvar"),
                "mvar" => ExprEntry::Unsupported("mvar"),
                other => return Err(format!("unknown expression kind {other:?}")),
            };
            self.exprs.push(entry);
            return Ok(());
        }
        let (kind, body) = match object.iter().next() {
            Some((kind, body)) if object.len() == 1 => (kind.as_str(), body),
            _ => return Err("not a name, level, expression or declaration".into()),
        };
        let (names, exprs) = (self.names.len(), self.exprs.len());
        let mut add = |kind: &'static str, body: &Json, value: bool| -> Result<(), String> {
            let entry = DeclEntry {
                kind,
                name: index(body.get("name"), "declaration name", names)?,
                level_params: indices(body.get("levelParams"), "levelParams", names)?,
                ty: index(body.get("type"), "declaration type", exprs)?,
                value: if value {
                    Some(index(body.get("value"), "declaration value", exprs)?)
                } else {
                    None
                },
            };
            let dotted = self.dotted(entry.name);
            if self
                .by_name
                .insert(dotted.clone(), self.decls.len())
                .is_some()
            {
                return Err(format!("{dotted} is declared twice"));
            }
            self.decls.push(entry);
            Ok(())
        };
        match kind {
            "axiom" => add("axiom", body, false),
            "thm" => add("thm", body, true),
            "def" => add("definition", body, false),
            "opaque" => add("opaque", body, false),
            "quot" => add("quot", body, false),
            "inductive" => {
                for (key, what) in [
                    ("types", "inductive"),
                    ("ctors", "constructor"),
                    ("recs", "recursor"),
                ] {
                    for item in body
                        .get(key)
                        .and_then(Json::as_array)
                        .ok_or("inductive block lacks a list")?
                    {
                        add(what, item, false)?;
                    }
                }
                Ok(())
            }
            other => Err(format!("unknown declaration kind {other:?}")),
        }
    }

    fn dotted(&self, mut index: u32) -> String {
        let mut parts = Vec::new();
        loop {
            match &self.names[index as usize] {
                NameEntry::Anon => break,
                NameEntry::Str(prefix, text) => {
                    parts.push(text.clone());
                    index = *prefix;
                }
                NameEntry::Num(prefix, n) => {
                    parts.push(n.to_string());
                    index = *prefix;
                }
            }
        }
        parts.reverse();
        parts.join(".")
    }

    /// A name of string components only.
    fn decl_name(&self, index: u32) -> Result<Name, ImportError> {
        let mut parts = Vec::new();
        let mut at = index;
        loop {
            match &self.names[at as usize] {
                NameEntry::Anon => break,
                NameEntry::Str(prefix, text) => {
                    parts.push(text.clone());
                    at = *prefix;
                }
                NameEntry::Num(..) => {
                    return Err(ImportError::Unsupported {
                        what: format!("numeric name component in {}", self.dotted(index)),
                    });
                }
            }
        }
        parts.reverse();
        Name::new(parts).map_err(|source| ImportError::Arena { source })
    }

    fn level_params(&self, params: &[u32]) -> Result<Vec<String>, ImportError> {
        params.iter().map(|p| self.param_name(*p)).collect()
    }

    fn param_name(&self, index: u32) -> Result<String, ImportError> {
        match &self.names[index as usize] {
            NameEntry::Str(0, text) => Ok(text.clone()),
            _ => Err(ImportError::Unsupported {
                what: format!("universe parameter name {}", self.dotted(index)),
            }),
        }
    }

    fn level(
        &self,
        index: u32,
        memo: &mut BTreeMap<u32, (Level, usize)>,
    ) -> Result<Level, ImportError> {
        const MAX_LEVEL_SIZE: usize = 4096;
        if let Some((level, _)) = memo.get(&index) {
            return Ok(level.clone());
        }
        let size_of =
            |memo: &BTreeMap<u32, (Level, usize)>, i: &u32| memo.get(i).map_or(1, |(_, s)| *s);
        let level = match self.levels[index as usize] {
            LevelEntry::Zero => Level::Zero,
            LevelEntry::Param(name) => Level::Param(self.param_name(name)?),
            LevelEntry::Succ(l) => Level::succ(self.level(l, memo)?),
            LevelEntry::Max(l, r) => Level::max(self.level(l, memo)?, self.level(r, memo)?),
            LevelEntry::IMax(l, r) => Level::imax(self.level(l, memo)?, self.level(r, memo)?),
        };
        let size = match self.levels[index as usize] {
            LevelEntry::Succ(l) => 1 + size_of(memo, &l),
            LevelEntry::Max(l, r) | LevelEntry::IMax(l, r) => {
                1 + size_of(memo, &l) + size_of(memo, &r)
            }
            _ => 1,
        };
        if level.depth() > MAX_LEVEL_DEPTH || size > MAX_LEVEL_SIZE {
            return Err(ImportError::Arena {
                source: ArenaError::TooDeep,
            });
        }
        memo.insert(index, (level.clone(), size));
        Ok(level)
    }
}

struct Importer<'e> {
    export: &'e Export,
    /// Declaration index -> its arena (CID, arena).
    decls: BTreeMap<usize, (Link, Arena)>,
    in_progress: BTreeSet<usize>,
    aliases: Aliases,
}

impl Importer<'_> {
    /// The declaration arena of the declaration named by name index `name`.
    fn decl_arena(&mut self, name: u32) -> Result<Link, ImportError> {
        let dotted = self.export.dotted(name);
        let index =
            *self
                .export
                .by_name
                .get(&dotted)
                .ok_or_else(|| ImportError::UnknownConstant {
                    name: dotted.clone(),
                })?;
        if let Some((cid, _)) = self.decls.get(&index) {
            return Ok(*cid);
        }
        if !self.in_progress.insert(index) {
            return Err(ImportError::Cycle { name: dotted });
        }
        let entry = &self.export.decls[index];
        let kind = match entry.kind {
            "axiom" => DeclKind::Axiom,
            "thm" => DeclKind::Theorem,
            other => {
                return Err(ImportError::Unsupported {
                    what: format!("{other} {dotted}"),
                });
            }
        };
        let decl = Decl {
            kind,
            name: self.export.decl_name(entry.name)?,
            level_params: self.export.level_params(&entry.level_params)?,
        };
        let arena = self.term(entry.ty, Some(decl))?;
        let cid = arena.cid();
        self.in_progress.remove(&index);
        self.decls.insert(index, (cid, arena));
        Ok(cid)
    }

    /// The canonical arena of expression `root`, recording binder aliases.
    fn term(&mut self, root: u32, decl: Option<Decl>) -> Result<Arena, ImportError> {
        let mut builder = ArenaBuilder::new();
        let mut built: BTreeMap<u32, Ref> = BTreeMap::new();
        let mut binders: BTreeMap<Ref, Binder> = BTreeMap::new();
        let mut levels = BTreeMap::new();
        let mut stack = vec![(root, false)];
        while let Some((e, expanded)) = stack.pop() {
            if built.contains_key(&e) {
                continue;
            }
            let entry = &self.export.exprs[e as usize];
            let children = match entry {
                ExprEntry::App(a, b) => vec![*a, *b],
                ExprEntry::Lam(_, a, b, _) | ExprEntry::Pi(_, a, b, _) => vec![*a, *b],
                _ => Vec::new(),
            };
            if !expanded && !children.is_empty() {
                stack.push((e, true));
                stack.extend(
                    children
                        .iter()
                        .rev()
                        .filter(|c| !built.contains_key(c))
                        .map(|c| (*c, false)),
                );
                continue;
            }
            let child = |i: usize| built[&children[i]];
            let r = match entry {
                ExprEntry::BVar(i) => {
                    builder.bvar(u32::try_from(*i).map_err(|_| ImportError::Unsupported {
                        what: format!("de Bruijn index {i}"),
                    })?)
                }
                ExprEntry::Sort(l) => builder.sort(self.export.level(*l, &mut levels)?),
                ExprEntry::Const(name, us) => {
                    let levels = us
                        .iter()
                        .map(|u| self.export.level(*u, &mut levels))
                        .collect::<Result<Vec<_>, _>>()?;
                    let cid = self.decl_arena(*name)?;
                    builder.constant(cid, levels)
                }
                ExprEntry::App(..) => builder.app(child(0), child(1)),
                ExprEntry::Lam(name, _, _, info) | ExprEntry::Pi(name, _, _, info) => {
                    let r = if matches!(entry, ExprEntry::Lam(..)) {
                        builder.lam(child(0), child(1))
                    } else {
                        builder.pi(child(0), child(1))
                    };
                    binders.entry(r).or_insert_with(|| Binder {
                        name: self.export.dotted(*name),
                        info: info.clone(),
                    });
                    r
                }
                ExprEntry::Unsupported(what) => {
                    return Err(ImportError::Unsupported {
                        what: (*what).to_owned(),
                    });
                }
            };
            built.insert(e, r);
        }
        let (arena, map) = builder
            .finish_with_map(built[&root], decl)
            .map_err(|source| ImportError::Arena { source })?;
        let cid = arena.cid();
        let aliases = self.aliases.entry(cid).or_default();
        for (r, binder) in binders {
            if let Some(Some(canonical)) = map.get(r.index()) {
                aliases.entry(*canonical).or_insert(binder);
            }
        }
        Ok(arena)
    }
}

/// Why NDJSON is not a lean4export 3.1 export.
#[derive(Debug)]
#[non_exhaustive]
pub enum ExportError {
    /// A line is not JSON.
    Json {
        /// One-based line number.
        line: usize,
        /// The JSON error.
        source: serde_json::Error,
    },
    /// A line is JSON but not a valid export item.
    Format {
        /// One-based line number.
        line: usize,
        /// What is wrong.
        message: String,
    },
}

impl fmt::Display for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExportError::Json { line, .. } => write!(f, "line {line} is not JSON"),
            ExportError::Format { line, message } => write!(f, "line {line}: {message}"),
        }
    }
}

impl std::error::Error for ExportError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ExportError::Json { source, .. } => Some(source),
            ExportError::Format { .. } => None,
        }
    }
}

/// Why an exported theorem cannot be imported as arenas.
#[derive(Debug)]
#[non_exhaustive]
pub enum ImportError {
    /// No declaration has this name.
    NoSuchTheorem {
        /// The name.
        name: String,
    },
    /// The declaration is not a theorem.
    NotATheorem {
        /// The name.
        name: String,
    },
    /// A constant is used but not declared in the export.
    UnknownConstant {
        /// The name.
        name: String,
    },
    /// Syntax or a declaration kind the profile does not support (let, lit, proj, mdata,
    /// definitions, inductives, numeric name components, ...).
    Unsupported {
        /// What.
        what: String,
    },
    /// A declaration's type uses itself.
    Cycle {
        /// The declaration.
        name: String,
    },
    /// The term does not make a valid arena.
    Arena {
        /// Why.
        source: ArenaError,
    },
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ImportError::NoSuchTheorem { name } => write!(f, "no declaration {name}"),
            ImportError::NotATheorem { name } => write!(f, "{name} is not a theorem"),
            ImportError::UnknownConstant { name } => write!(f, "unknown constant {name}"),
            ImportError::Unsupported { what } => write!(f, "unsupported: {what}"),
            ImportError::Cycle { name } => write!(f, "the type of {name} uses {name}"),
            ImportError::Arena { source } => write!(f, "invalid arena: {source}"),
        }
    }
}

impl std::error::Error for ImportError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ImportError::Arena { source } => Some(source),
            _ => None,
        }
    }
}

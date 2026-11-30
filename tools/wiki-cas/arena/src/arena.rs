//! The arenaV1 record: Lean kernel syntax as a dense, one-based, canonical row arena.

use std::collections::BTreeMap;
use std::fmt;
use std::num::NonZeroU32;

use covalence_lib_cid::{Bdasl, Cid, Codec, HashFn};
use covalence_lib_dasl::Value;

use crate::value::{closed, field, link, list, string, uint};

/// A DASL link (tag-42 CID). Arena links are DRISL BLAKE3 CIDs.
pub type Link = Cid<Bdasl>;

/// The `$type` of an arena record.
pub const ARENA_TYPE: &str = "inc.compsci.covalence.wiki.arenaV1";

/// The deepest level expression an arena accepts, counting each `succ`, `max`, `imax` and
/// `param` list as one. It keeps every arena within DRISL's nesting limit.
pub const MAX_LEVEL_DEPTH: usize = 120;

/// The DRISL BLAKE3 CID of `bytes`, the name of every arena.
pub fn drisl_cid(bytes: &[u8]) -> Link {
    Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, bytes)
}

macro_rules! one_based {
    ($(#[$doc:meta])* $name:ident, $prefix:literal) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(NonZeroU32);

        impl $name {
            /// The id with this one-based value, or `None` for zero.
            pub const fn new(one_based: u32) -> Option<Self> {
                match NonZeroU32::new(one_based) {
                    Some(value) => Some(Self(value)),
                    None => None,
                }
            }

            /// The one-based value.
            pub const fn get(self) -> u32 {
                self.0.get()
            }

            /// The zero-based position.
            pub(crate) fn index(self) -> usize {
                self.0.get() as usize - 1
            }

            /// The id of a zero-based position, or `None` past `u32::MAX`.
            pub(crate) fn at(index: usize) -> Option<Self> {
                u32::try_from(index).ok()?.checked_add(1).and_then(Self::new)
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!($prefix, "{}"), self.get())
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}", self.get())
            }
        }
    };
}

one_based!(
    /// A one-based row number: the row at position `Ref - 1`. Zero is never valid.
    Ref,
    "#"
);
one_based!(
    /// A one-based import number: the link at position `ImportId - 1`. Zero is never valid.
    ImportId,
    "@"
);

/// A universe level, as written (levels are not normalized).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    /// `0`.
    Zero,
    /// `["succ", L]`.
    Succ(Box<Level>),
    /// `["max", L, L]`.
    Max(Box<Level>, Box<Level>),
    /// `["imax", L, L]`.
    IMax(Box<Level>, Box<Level>),
    /// `["param", "u"]`.
    Param(String),
}

impl Level {
    /// `succ level`.
    pub fn succ(level: Level) -> Level {
        Level::Succ(Box::new(level))
    }

    /// `max left right`.
    pub fn max(left: Level, right: Level) -> Level {
        Level::Max(Box::new(left), Box::new(right))
    }

    /// `imax left right`.
    pub fn imax(left: Level, right: Level) -> Level {
        Level::IMax(Box::new(left), Box::new(right))
    }

    /// The universe parameter `name`.
    pub fn param(name: impl Into<String>) -> Level {
        Level::Param(name.into())
    }

    /// Nesting depth, counting each list form as one.
    pub fn depth(&self) -> usize {
        match self {
            Level::Zero => 0,
            Level::Param(_) => 1,
            Level::Succ(level) => 1 + level.depth(),
            Level::Max(left, right) | Level::IMax(left, right) => {
                1 + left.depth().max(right.depth())
            }
        }
    }

    /// The universe parameters, left to right, with repeats.
    pub fn params<'a>(&'a self, out: &mut Vec<&'a str>) {
        match self {
            Level::Zero => {}
            Level::Param(name) => out.push(name),
            Level::Succ(level) => level.params(out),
            Level::Max(left, right) | Level::IMax(left, right) => {
                left.params(out);
                right.params(out);
            }
        }
    }

    fn to_value(&self) -> Value {
        let tagged = |tag: &str, rest: Vec<Value>| {
            Value::List(
                [Value::String(tag.into())]
                    .into_iter()
                    .chain(rest)
                    .collect(),
            )
        };
        match self {
            Level::Zero => Value::Integer(0),
            Level::Succ(level) => tagged("succ", vec![level.to_value()]),
            Level::Max(left, right) => tagged("max", vec![left.to_value(), right.to_value()]),
            Level::IMax(left, right) => tagged("imax", vec![left.to_value(), right.to_value()]),
            Level::Param(name) => tagged("param", vec![Value::String(name.clone())]),
        }
    }

    fn from_value(value: &Value, at: &str, depth: usize) -> Result<Level, ArenaError> {
        if let Value::Integer(0) = value {
            return Ok(Level::Zero);
        }
        if depth >= MAX_LEVEL_DEPTH {
            return Err(ArenaError::TooDeep);
        }
        let shape = || ArenaError::Shape {
            at: at.to_owned(),
            expected: "a level: 0, [\"succ\", L], [\"max\", L, L], [\"imax\", L, L] or [\"param\", name]",
        };
        let Value::List(items) = value else {
            return Err(shape());
        };
        let Some(Value::String(tag)) = items.first() else {
            return Err(shape());
        };
        let sub = |i: usize| Level::from_value(&items[i], &format!("{at}[{i}]"), depth + 1);
        match (tag.as_str(), items.len()) {
            ("succ", 2) => Ok(Level::succ(sub(1)?)),
            ("max", 3) => Ok(Level::max(sub(1)?, sub(2)?)),
            ("imax", 3) => Ok(Level::imax(sub(1)?, sub(2)?)),
            ("param", 2) => {
                let name = string(&items[1], &format!("{at}[1]"))?;
                check_component(name, &format!("{at}[1]"))?;
                Ok(Level::Param(name.to_owned()))
            }
            ("succ" | "max" | "imax" | "param", _) => Err(shape()),
            ("mvar", _) => Err(ArenaError::Unsupported {
                at: at.to_owned(),
                syntax: "level mvar".into(),
            }),
            _ => Err(ArenaError::BadTag {
                at: at.to_owned(),
                tag: tag.clone(),
            }),
        }
    }
}

/// One arena row. Children are Refs of earlier rows.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Row {
    /// `["bvar", i]`: de Bruijn index `i`.
    BVar(u32),
    /// `["sort", L]`.
    Sort(Level),
    /// `["const", ImportId, [L...]]`: the declaration arena at that import, at these levels.
    Const(ImportId, Vec<Level>),
    /// `["app", f, a]`.
    App(Ref, Ref),
    /// `["lam", t, b]`: binder type and body. Binder name and info are aliases.
    Lam(Ref, Ref),
    /// `["pi", t, b]`: binder type and body. Binder name and info are aliases.
    Pi(Ref, Ref),
}

impl Row {
    /// The child rows, left to right.
    pub fn children(&self) -> impl DoubleEndedIterator<Item = Ref> + use<> {
        let pair = match self {
            Row::App(a, b) | Row::Lam(a, b) | Row::Pi(a, b) => Some([*a, *b]),
            _ => None,
        };
        pair.into_iter().flatten()
    }

    /// The levels in this row, left to right.
    pub fn levels(&self) -> &[Level] {
        match self {
            Row::Sort(level) => std::slice::from_ref(level),
            Row::Const(_, levels) => levels,
            _ => &[],
        }
    }

    fn with_children(&self, mut map: impl FnMut(Ref) -> Ref) -> Row {
        match self {
            Row::App(a, b) => Row::App(map(*a), map(*b)),
            Row::Lam(a, b) => Row::Lam(map(*a), map(*b)),
            Row::Pi(a, b) => Row::Pi(map(*a), map(*b)),
            other => other.clone(),
        }
    }

    fn to_value(&self) -> Value {
        let tagged = |tag: &str, rest: Vec<Value>| {
            Value::List(
                [Value::String(tag.into())]
                    .into_iter()
                    .chain(rest)
                    .collect(),
            )
        };
        let r = |r: &Ref| Value::Integer(r.get().into());
        match self {
            Row::BVar(i) => tagged("bvar", vec![Value::Integer((*i).into())]),
            Row::Sort(level) => tagged("sort", vec![level.to_value()]),
            Row::Const(import, levels) => tagged(
                "const",
                vec![
                    Value::Integer(import.get().into()),
                    Value::List(levels.iter().map(Level::to_value).collect()),
                ],
            ),
            Row::App(f, a) => tagged("app", vec![r(f), r(a)]),
            Row::Lam(t, b) => tagged("lam", vec![r(t), r(b)]),
            Row::Pi(t, b) => tagged("pi", vec![r(t), r(b)]),
        }
    }

    /// Decode the row at `own` (one-based) of an arena with `imports` imports.
    fn from_value(value: &Value, own: Ref, imports: usize) -> Result<Row, ArenaError> {
        let at = format!("rows[{}]", own.index());
        let items = list(value, &at)?;
        let Some(Value::String(tag)) = items.first() else {
            return Err(ArenaError::Shape {
                at,
                expected: "a row: a list starting with its tag",
            });
        };
        let arity = |n: usize, expected: &'static str| {
            if items.len() == n {
                Ok(())
            } else {
                Err(ArenaError::Shape {
                    at: at.clone(),
                    expected,
                })
            }
        };
        let child = |i: usize| -> Result<Ref, ArenaError> {
            let at = format!("{at}[{i}]");
            let target = uint(&items[i], &at)?;
            if target == 0 {
                return Err(ArenaError::ZeroRef { at });
            }
            if target >= u64::from(own.get()) {
                return Err(ArenaError::ForwardRef { row: own, target });
            }
            Ok(Ref::new(target as u32).expect("nonzero and below a u32 Ref"))
        };
        match tag.as_str() {
            "bvar" => {
                arity(2, "[\"bvar\", i]")?;
                let at = format!("{at}[1]");
                let index = uint(&items[1], &at)?;
                let index = u32::try_from(index).map_err(|_| ArenaError::Shape {
                    at,
                    expected: "a de Bruijn index below 2^32",
                })?;
                Ok(Row::BVar(index))
            }
            "sort" => {
                arity(2, "[\"sort\", L]")?;
                Ok(Row::Sort(Level::from_value(
                    &items[1],
                    &format!("{at}[1]"),
                    0,
                )?))
            }
            "const" => {
                arity(3, "[\"const\", ImportId, [L...]]")?;
                let import_at = format!("{at}[1]");
                let import = uint(&items[1], &import_at)?;
                if import == 0 {
                    return Err(ArenaError::ZeroRef { at: import_at });
                }
                if import > imports as u64 {
                    return Err(ArenaError::ImportOutOfRange {
                        row: own,
                        import,
                        imports,
                    });
                }
                let levels_at = format!("{at}[2]");
                let levels = list(&items[2], &levels_at)?
                    .iter()
                    .enumerate()
                    .map(|(i, level)| Level::from_value(level, &format!("{levels_at}[{i}]"), 0))
                    .collect::<Result<_, _>>()?;
                let import = ImportId::new(import as u32).expect("nonzero and within the imports");
                Ok(Row::Const(import, levels))
            }
            "app" | "lam" | "pi" => {
                arity(3, "[tag, Ref, Ref]")?;
                let (a, b) = (child(1)?, child(2)?);
                Ok(match tag.as_str() {
                    "app" => Row::App(a, b),
                    "lam" => Row::Lam(a, b),
                    _ => Row::Pi(a, b),
                })
            }
            "let" | "lit" | "proj" | "mdata" | "fvar" | "mvar" => Err(ArenaError::Unsupported {
                at,
                syntax: tag.clone(),
            }),
            _ => Err(ArenaError::BadTag {
                at,
                tag: tag.clone(),
            }),
        }
    }
}

/// A Lean name made of string components; numeric components are not supported.
///
/// No component is empty or contains `.`, so the dotted form names it unambiguously.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name(Vec<String>);

impl Name {
    /// The name with these components.
    pub fn new(components: Vec<String>) -> Result<Name, ArenaError> {
        let dotted = components.join(".");
        if components.is_empty() {
            return Err(ArenaError::BadName {
                at: "name".into(),
                name: dotted,
            });
        }
        for component in &components {
            check_component(component, "name").map_err(|_| ArenaError::BadName {
                at: "name".into(),
                name: dotted.clone(),
            })?;
        }
        Ok(Name(components))
    }

    /// The name of a dotted string such as `Wiki.Order.le`.
    pub fn parse(dotted: &str) -> Result<Name, ArenaError> {
        Name::new(dotted.split('.').map(str::to_owned).collect())
    }

    /// The components.
    pub fn components(&self) -> &[String] {
        &self.0
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.join("."))
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{self}`")
    }
}

/// A name component or universe parameter must be non-empty and free of `.`.
fn check_component(component: &str, at: &str) -> Result<(), ArenaError> {
    if component.is_empty() || component.contains('.') {
        return Err(ArenaError::BadName {
            at: at.to_owned(),
            name: component.to_owned(),
        });
    }
    Ok(())
}

/// What a declaration arena declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclKind {
    /// A theory primitive: a type constant or a proposition assumed true.
    Axiom,
    /// A lemma used as an assumption; its root is the lemma claim's sentence.
    Theorem,
}

impl DeclKind {
    /// `"axiom"` or `"theorem"`.
    pub fn as_str(self) -> &'static str {
        match self {
            DeclKind::Axiom => "axiom",
            DeclKind::Theorem => "theorem",
        }
    }
}

/// The `decl` of a declaration arena.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Decl {
    /// Axiom or theorem.
    pub kind: DeclKind,
    /// The constant's name.
    pub name: Name,
    /// Universe parameters, in declaration order (not a set).
    pub level_params: Vec<String>,
}

impl Decl {
    fn to_value(&self) -> Value {
        Value::Map(BTreeMap::from([
            ("kind".to_owned(), Value::String(self.kind.as_str().into())),
            (
                "name".to_owned(),
                Value::List(
                    self.name
                        .components()
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            ),
            (
                "levelParams".to_owned(),
                Value::List(
                    self.level_params
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            ),
        ]))
    }

    fn from_value(value: &Value) -> Result<Decl, ArenaError> {
        let at = "decl";
        let map = closed(value, at, &["kind", "name", "levelParams"])?;
        let kind = match string(field(map, at, "kind")?, "decl.kind")? {
            "axiom" => DeclKind::Axiom,
            "theorem" => DeclKind::Theorem,
            other => {
                return Err(ArenaError::BadTag {
                    at: "decl.kind".into(),
                    tag: other.to_owned(),
                });
            }
        };
        let strings = |key: &'static str| -> Result<Vec<String>, ArenaError> {
            let at = format!("decl.{key}");
            list(field(map, "decl", key)?, &at)?
                .iter()
                .enumerate()
                .map(|(i, item)| string(item, &format!("{at}[{i}]")).map(str::to_owned))
                .collect()
        };
        let name = Name::new(strings("name")?).map_err(|error| match error {
            ArenaError::BadName { name, .. } => ArenaError::BadName {
                at: "decl.name".into(),
                name,
            },
            other => other,
        })?;
        let level_params = strings("levelParams")?;
        Ok(Decl {
            kind,
            name,
            level_params,
        })
    }

    fn check(&self) -> Result<(), ArenaError> {
        let mut seen = std::collections::BTreeSet::new();
        for param in &self.level_params {
            check_component(param, "decl.levelParams")?;
            if !seen.insert(param.as_str()) {
                return Err(ArenaError::DuplicateLevelParam {
                    name: param.clone(),
                });
            }
        }
        Ok(())
    }
}

/// A decoded, validated, canonical arenaV1.
///
/// Every value of this type is canonical, so equal terms have equal bytes and CIDs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arena {
    imports: Vec<Link>,
    rows: Vec<Row>,
    root: Ref,
    decl: Option<Decl>,
}

impl Arena {
    /// Validate the parts of an arena: references, ranges, names, universe parameters,
    /// closedness of the root and canonical form.
    pub fn from_parts(
        imports: Vec<Link>,
        rows: Vec<Row>,
        root: Ref,
        decl: Option<Decl>,
    ) -> Result<Arena, ArenaError> {
        if root.index() >= rows.len() {
            return Err(ArenaError::RootOutOfRange {
                root: root.get().into(),
                rows: rows.len(),
            });
        }
        let mut loose: Vec<u64> = Vec::with_capacity(rows.len());
        let mut params = Vec::new();
        for (index, row) in rows.iter().enumerate() {
            let own = Ref::at(index).ok_or(ArenaError::TooLarge)?;
            for child in row.children() {
                if child >= own {
                    return Err(ArenaError::ForwardRef {
                        row: own,
                        target: child.get().into(),
                    });
                }
            }
            if let Row::Const(import, _) = row
                && import.index() >= imports.len()
            {
                return Err(ArenaError::ImportOutOfRange {
                    row: own,
                    import: import.get().into(),
                    imports: imports.len(),
                });
            }
            for level in row.levels() {
                if level.depth() > MAX_LEVEL_DEPTH {
                    return Err(ArenaError::TooDeep);
                }
                level.params(&mut params);
            }
            let open = |r: &Ref| loose[r.index()];
            let here = match row {
                Row::BVar(i) => u64::from(*i) + 1,
                Row::Sort(_) | Row::Const(..) => 0,
                Row::App(f, a) => open(f).max(open(a)),
                Row::Lam(t, b) | Row::Pi(t, b) => open(t).max(open(b).saturating_sub(1)),
            };
            loose.push(here);
        }
        for param in &params {
            check_component(param, "rows")?;
        }
        if let Some(decl) = &decl {
            decl.check()?;
            if let Some(param) = params
                .iter()
                .find(|p| !decl.level_params.iter().any(|d| d == *p))
            {
                return Err(ArenaError::UndeclaredLevelParam {
                    name: (*param).to_owned(),
                });
            }
        }
        if loose[root.index()] != 0 {
            return Err(ArenaError::OpenTerm);
        }
        let (canonical_imports, canonical_rows, canonical_root, _) =
            canonicalize(&imports, &rows, root);
        if (&canonical_imports, &canonical_rows, canonical_root) != (&imports, &rows, root) {
            return Err(ArenaError::NonCanonical);
        }
        Ok(Arena {
            imports,
            rows,
            root,
            decl,
        })
    }

    /// Decode strict DRISL bytes.
    pub fn decode(bytes: &[u8]) -> Result<Arena, ArenaError> {
        let value = Value::decode(bytes).map_err(|source| ArenaError::Drisl { source })?;
        Arena::from_value(&value)
    }

    /// Decode a DASL value: closed fields, exact `$type`, then [`Arena::from_parts`].
    pub fn from_value(value: &Value) -> Result<Arena, ArenaError> {
        let map = closed(
            value,
            "arena",
            &["$type", "imports", "rows", "root", "decl"],
        )?;
        match map.get("$type") {
            Some(Value::String(found)) if found == ARENA_TYPE => {}
            Some(Value::String(found)) => {
                return Err(ArenaError::Type {
                    found: Some(found.clone()),
                });
            }
            Some(_) => {
                return Err(ArenaError::Shape {
                    at: "$type".into(),
                    expected: "a string",
                });
            }
            None => return Err(ArenaError::Type { found: None }),
        }
        let imports = list(field(map, "arena", "imports")?, "imports")?
            .iter()
            .enumerate()
            .map(|(i, item)| link(item, &format!("imports[{i}]")))
            .collect::<Result<Vec<_>, _>>()?;
        let row_values = list(field(map, "arena", "rows")?, "rows")?;
        let mut rows = Vec::with_capacity(row_values.len());
        for (index, value) in row_values.iter().enumerate() {
            let own = Ref::at(index).ok_or(ArenaError::TooLarge)?;
            rows.push(Row::from_value(value, own, imports.len())?);
        }
        let root = uint(field(map, "arena", "root")?, "root")?;
        if root == 0 {
            return Err(ArenaError::ZeroRef { at: "root".into() });
        }
        if root > rows.len() as u64 {
            return Err(ArenaError::RootOutOfRange {
                root,
                rows: rows.len(),
            });
        }
        let root = Ref::new(root as u32).expect("nonzero and within the rows");
        let decl = map.get("decl").map(Decl::from_value).transpose()?;
        Arena::from_parts(imports, rows, root, decl)
    }

    /// The DASL value of this arena.
    pub fn to_value(&self) -> Value {
        let mut map = BTreeMap::from([
            ("$type".to_owned(), Value::String(ARENA_TYPE.into())),
            (
                "imports".to_owned(),
                Value::List(self.imports.iter().copied().map(Value::Link).collect()),
            ),
            (
                "rows".to_owned(),
                Value::List(self.rows.iter().map(Row::to_value).collect()),
            ),
            ("root".to_owned(), Value::Integer(self.root.get().into())),
        ]);
        if let Some(decl) = &self.decl {
            map.insert("decl".to_owned(), decl.to_value());
        }
        Value::Map(map)
    }

    /// The canonical DRISL bytes.
    pub fn encode(&self) -> Vec<u8> {
        self.to_value()
            .encode()
            .expect("validated arenas are within DRISL's nesting limit")
    }

    /// The DRISL BLAKE3 CID of [`Arena::encode`].
    pub fn cid(&self) -> Link {
        drisl_cid(&self.encode())
    }

    /// Imported declaration arenas; `ImportId` n is position n - 1.
    pub fn imports(&self) -> &[Link] {
        &self.imports
    }

    /// The rows; `Ref` n is position n - 1.
    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// The denoted expression.
    pub fn root(&self) -> Ref {
        self.root
    }

    /// Present only for declaration arenas.
    pub fn decl(&self) -> Option<&Decl> {
        self.decl.as_ref()
    }

    /// The row `r`.
    pub fn row(&self, r: Ref) -> &Row {
        &self.rows[r.index()]
    }

    /// The link of import `id`.
    pub fn import(&self, id: ImportId) -> &Link {
        &self.imports[id.index()]
    }

    /// The same rows with another `decl` (for example a lemma's sentence as its
    /// theorem-kind declaration), validated again.
    pub fn with_decl(&self, decl: Option<Decl>) -> Result<Arena, ArenaError> {
        Arena::from_parts(self.imports.clone(), self.rows.clone(), self.root, decl)
    }

    /// The universe parameters used by the rows, in first-use order.
    pub fn level_params_used(&self) -> Vec<String> {
        let mut params = Vec::new();
        for row in &self.rows {
            for level in row.levels() {
                level.params(&mut params);
            }
        }
        let mut seen = std::collections::BTreeSet::new();
        params
            .into_iter()
            .filter(|p| seen.insert(*p))
            .map(str::to_owned)
            .collect()
    }
}

/// The canonical form of the term at `root`: rows in post-order of a depth-first traversal
/// from `root`, children left to right, each distinct row once (a row gets its Ref when first
/// completed), and imports renumbered by first use. Also returns the new Ref of each old row
/// reachable from `root`.
///
/// Requires every child Ref to be below its row and every ImportId to be in range.
pub(crate) fn canonicalize(
    imports: &[Link],
    rows: &[Row],
    root: Ref,
) -> (Vec<Link>, Vec<Row>, Ref, Vec<Option<Ref>>) {
    let mut new_of: Vec<Option<Ref>> = vec![None; rows.len()];
    let mut new_rows: Vec<Row> = Vec::new();
    let mut row_ids: BTreeMap<Row, Ref> = BTreeMap::new();
    let mut new_imports: Vec<Link> = Vec::new();
    let mut import_ids: BTreeMap<Link, ImportId> = BTreeMap::new();
    let mut stack = vec![(root, false)];
    while let Some((old, expanded)) = stack.pop() {
        if new_of[old.index()].is_some() {
            continue;
        }
        let row = &rows[old.index()];
        if !expanded {
            stack.push((old, true));
            stack.extend(
                row.children()
                    .rev()
                    .filter(|child| new_of[child.index()].is_none())
                    .map(|child| (child, false)),
            );
            continue;
        }
        let mut new_row =
            row.with_children(|child| new_of[child.index()].expect("children complete first"));
        if let Row::Const(import, levels) = &new_row {
            let link = imports[import.index()];
            let next = ImportId::at(new_imports.len()).expect("fewer imports than rows");
            let id = *import_ids.entry(link).or_insert_with(|| {
                new_imports.push(link);
                next
            });
            new_row = Row::Const(id, levels.clone());
        }
        let next = Ref::at(new_rows.len()).expect("no more rows than the input");
        let id = match row_ids.get(&new_row) {
            Some(id) => *id,
            None => {
                new_rows.push(new_row.clone());
                row_ids.insert(new_row, next);
                next
            }
        };
        new_of[old.index()] = Some(id);
    }
    let new_root = new_of[root.index()].expect("the root is complete");
    (new_imports, new_rows, new_root, new_of)
}

/// Why bytes or parts are not a valid arenaV1.
#[derive(Debug)]
#[non_exhaustive]
pub enum ArenaError {
    /// The bytes are not one strict DRISL value.
    Drisl {
        /// The DRISL error.
        source: covalence_lib_dasl::Error,
    },
    /// `$type` is missing or is not [`ARENA_TYPE`].
    Type {
        /// The `$type` found, if any.
        found: Option<String>,
    },
    /// A required field is missing.
    MissingField {
        /// Where.
        at: String,
        /// The field.
        field: &'static str,
    },
    /// A field the record does not define (records are closed).
    UnknownField {
        /// Where.
        at: String,
        /// The field.
        field: String,
    },
    /// A value has the wrong kind or is out of range.
    Shape {
        /// Where.
        at: String,
        /// What was expected.
        expected: &'static str,
    },
    /// A Ref or ImportId is zero.
    ZeroRef {
        /// Where.
        at: String,
    },
    /// A row refers to itself or to a later row.
    ForwardRef {
        /// The row.
        row: Ref,
        /// The Ref it uses.
        target: u64,
    },
    /// A `const` row's ImportId is past the imports.
    ImportOutOfRange {
        /// The row.
        row: Ref,
        /// The ImportId.
        import: u64,
        /// How many imports there are.
        imports: usize,
    },
    /// The root is past the rows.
    RootOutOfRange {
        /// The root.
        root: u64,
        /// How many rows there are.
        rows: usize,
    },
    /// An unknown row, level or declaration-kind tag.
    BadTag {
        /// Where.
        at: String,
        /// The tag.
        tag: String,
    },
    /// Lean syntax the profile does not support: let, lit, proj, mdata, fvar or mvar.
    Unsupported {
        /// Where.
        at: String,
        /// The syntax.
        syntax: String,
    },
    /// A name or universe parameter is empty or has an empty or dotted component.
    BadName {
        /// Where.
        at: String,
        /// The name.
        name: String,
    },
    /// A declaration lists a universe parameter twice.
    DuplicateLevelParam {
        /// The parameter.
        name: String,
    },
    /// A declaration arena uses a universe parameter it does not declare.
    UndeclaredLevelParam {
        /// The parameter.
        name: String,
    },
    /// The root has loose bound variables.
    OpenTerm,
    /// Not the canonical form of the term at the root: unreachable, duplicate or
    /// out-of-order rows, or imports not numbered by first use.
    NonCanonical,
    /// A level is nested deeper than [`MAX_LEVEL_DEPTH`].
    TooDeep,
    /// More than `u32::MAX` rows.
    TooLarge,
}

impl fmt::Display for ArenaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ArenaError::Drisl { .. } => write!(f, "not one strict DRISL value"),
            ArenaError::Type { found: Some(found) } => {
                write!(f, "$type is {found:?}, not {ARENA_TYPE:?}")
            }
            ArenaError::Type { found: None } => write!(f, "$type is missing"),
            ArenaError::MissingField { at, field } => write!(f, "{at} has no field {field:?}"),
            ArenaError::UnknownField { at, field } => write!(f, "{at} has unknown field {field:?}"),
            ArenaError::Shape { at, expected } => write!(f, "{at} is not {expected}"),
            ArenaError::ZeroRef { at } => {
                write!(f, "{at} is zero; Refs and ImportIds are one-based")
            }
            ArenaError::ForwardRef { row, target } => {
                write!(
                    f,
                    "row {row} refers to row {target}, which is not before it"
                )
            }
            ArenaError::ImportOutOfRange {
                row,
                import,
                imports,
            } => {
                write!(f, "row {row} uses import {import} of {imports}")
            }
            ArenaError::RootOutOfRange { root, rows } => {
                write!(f, "root {root} is past the {rows} rows")
            }
            ArenaError::BadTag { at, tag } => write!(f, "{at} has unknown tag {tag:?}"),
            ArenaError::Unsupported { at, syntax } => {
                write!(f, "{at} uses unsupported Lean syntax {syntax}")
            }
            ArenaError::BadName { at, name } => write!(
                f,
                "{at} {name:?} is not a name of non-empty, undotted components"
            ),
            ArenaError::DuplicateLevelParam { name } => {
                write!(f, "universe parameter {name:?} is declared twice")
            }
            ArenaError::UndeclaredLevelParam { name } => {
                write!(f, "universe parameter {name:?} is not declared")
            }
            ArenaError::OpenTerm => write!(f, "the root has loose bound variables"),
            ArenaError::NonCanonical => write!(f, "the arena is not in canonical form"),
            ArenaError::TooDeep => write!(f, "a level is nested deeper than {MAX_LEVEL_DEPTH}"),
            ArenaError::TooLarge => write!(f, "more than 2^32 - 1 rows"),
        }
    }
}

impl std::error::Error for ArenaError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ArenaError::Drisl { source } => Some(source),
            _ => None,
        }
    }
}

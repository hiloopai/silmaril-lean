//! Writing arenas as a lean4export 3.1 NDJSON environment a Lean kernel can check.
//!
//! The kernel format addresses constants by name. [`write_ndjson`] therefore writes a `const`
//! row only when the import it names is itself one of the written declarations, by CID, so
//! that the name denotes exactly that declaration (names are unique among the written
//! declarations). [`write_ndjson_by_name`] is the diagnostic projection: a `const` row means
//! whatever written declaration has the import's name, or none. Binders get the synthetic
//! name `x` and default binder info.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use crate::arena::{Arena, Level, Link, Name, Row};

/// The name of the claim theorem: `_wiki.claim`.
pub const CLAIM_NAME: [&str; 2] = ["_wiki", "claim"];

/// The name every binder gets.
pub const BINDER_NAME: &str = "x";

/// Write `decls` (declaration arenas, in this order) as axioms, then optionally the claim
/// theorem `_wiki.claim : sentence := proof`.
///
/// `arenas` must hold every arena in `decls` and every arena any written arena imports.
/// The claim's universe parameters are those its sentence uses, in first-use order.
///
/// Exact: every import of a written arena must be one of `decls`, by CID; otherwise
/// [`WriteError::NotInEnvironment`]. (The declaration order is left to the kernel.)
pub fn write_ndjson(
    decls: &[Link],
    claim: Option<(&Arena, &Arena)>,
    arenas: &BTreeMap<Link, Arena>,
) -> Result<String, WriteError> {
    write(decls, claim, arenas, true)
}

/// [`write_ndjson`] for diagnostic rechecking under a different context: a `const` row is
/// written by its import's name whether or not that import is one of `decls`, so the kernel
/// sees whatever declaration of that name `decls` holds. Its output never checks the exact
/// inputs a proof names.
pub fn write_ndjson_by_name(
    decls: &[Link],
    claim: Option<(&Arena, &Arena)>,
    arenas: &BTreeMap<Link, Arena>,
) -> Result<String, WriteError> {
    write(decls, claim, arenas, false)
}

fn write(
    decls: &[Link],
    claim: Option<(&Arena, &Arena)>,
    arenas: &BTreeMap<Link, Arena>,
    exact: bool,
) -> Result<String, WriteError> {
    let mut names = BTreeSet::new();
    for cid in decls {
        let decl = decl_of(arenas, cid)?;
        if !names.insert(decl.name.clone()) {
            return Err(WriteError::DuplicateName {
                name: decl.name.clone(),
            });
        }
    }
    if claim.is_some() {
        let claim_name = Name::new(CLAIM_NAME.map(str::to_owned).to_vec()).expect("a valid name");
        if names.contains(&claim_name) {
            return Err(WriteError::DuplicateName { name: claim_name });
        }
    }
    let mut writer = Writer::new(arenas, exact.then(|| decls.iter().copied().collect()));
    for cid in decls {
        let arena = &arenas[cid];
        let decl = arena.decl().expect("checked above");
        let params = writer.params(&decl.level_params)?;
        let ty = writer.arena(arena)?;
        let name = writer.name(decl.name.components())?;
        writeln!(
            writer.out,
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":{},\"name\":{name},\"type\":{ty}}}}}",
            json_list(&params)
        )
        .expect("writing to a String");
    }
    if let Some((sentence, proof)) = claim {
        let params = writer.params(&sentence.level_params_used())?;
        let ty = writer.arena(sentence)?;
        let value = writer.arena(proof)?;
        let name = writer.name(&CLAIM_NAME.map(str::to_owned))?;
        writeln!(
            writer.out,
            "{{\"thm\":{{\"all\":[{name}],\"levelParams\":{},\"name\":{name},\"type\":{ty},\"value\":{value}}}}}",
            json_list(&params)
        )
        .expect("writing to a String");
    }
    Ok(writer.out)
}

/// An order of `decls` in which each declaration follows the declarations of `decls` whose
/// names its rows use: a depth-first post-order from each of `decls` in turn, following
/// imports in import order. Names not declared in `decls` are left for the kernel to reject.
/// When every import is one of `decls` by CID (what [`write_ndjson`] requires), following
/// names is following CIDs.
pub fn dependency_order(
    decls: &[Link],
    arenas: &BTreeMap<Link, Arena>,
) -> Result<Vec<Link>, WriteError> {
    let mut by_name: BTreeMap<&Name, Link> = BTreeMap::new();
    for cid in decls {
        let decl = decl_of(arenas, cid)?;
        if by_name.insert(&decl.name, *cid).is_some() {
            return Err(WriteError::DuplicateName {
                name: decl.name.clone(),
            });
        }
    }
    let deps = |cid: &Link| -> Result<Vec<Link>, WriteError> {
        let mut out = Vec::new();
        for import in arenas[cid].imports() {
            let name = &decl_of(arenas, import)?.name;
            if let Some(dep) = by_name.get(name)
                && dep != cid
            {
                out.push(*dep);
            }
        }
        Ok(out)
    };
    let mut order = Vec::with_capacity(decls.len());
    let mut state: BTreeMap<Link, bool> = BTreeMap::new(); // false: on the stack, true: done
    for start in decls {
        let mut stack = vec![(*start, false)];
        while let Some((cid, expanded)) = stack.pop() {
            if expanded {
                state.insert(cid, true);
                order.push(cid);
                continue;
            }
            if state.contains_key(&cid) {
                continue;
            }
            state.insert(cid, false);
            stack.push((cid, true));
            for dep in deps(&cid)?.into_iter().rev() {
                if !state.contains_key(&dep) {
                    stack.push((dep, false));
                }
            }
        }
    }
    Ok(order)
}

fn decl_of<'a>(
    arenas: &'a BTreeMap<Link, Arena>,
    cid: &Link,
) -> Result<&'a crate::Decl, WriteError> {
    arenas
        .get(cid)
        .ok_or(WriteError::MissingArena { cid: *cid })?
        .decl()
        .ok_or(WriteError::NotADecl { cid: *cid })
}

fn json_list(items: &[u32]) -> String {
    let mut out = String::from("[");
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(out, "{item}").expect("writing to a String");
    }
    out.push(']');
    out
}

/// nanoda addresses names, levels and expressions with 31-bit indices.
const MAX_INDEX: u32 = (1 << 31) - 1;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LevelKey {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum ExprKey {
    BVar(u16),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
}

/// Hash-conses names, levels and expressions across everything written, because nanoda's
/// parser rejects a repeated item.
struct Writer<'a> {
    arenas: &'a BTreeMap<Link, Arena>,
    /// The written declarations, when constants must name one of them exactly.
    exact: Option<BTreeSet<Link>>,
    out: String,
    names: BTreeMap<(u32, String), u32>,
    levels: BTreeMap<LevelKey, u32>,
    exprs: BTreeMap<ExprKey, u32>,
}

impl<'a> Writer<'a> {
    fn new(arenas: &'a BTreeMap<Link, Arena>, exact: Option<BTreeSet<Link>>) -> Self {
        Writer {
            arenas,
            exact,
            out: String::from(
                "{\"meta\":{\"exporter\":{\"name\":\"wiki-arena\",\"version\":\"1\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"\"}}}\n",
            ),
            names: BTreeMap::new(),
            levels: BTreeMap::new(),
            exprs: BTreeMap::new(),
        }
    }

    fn name(&mut self, components: &[String]) -> Result<u32, WriteError> {
        let mut prefix = 0; // the anonymous name
        for component in components {
            let key = (prefix, component.clone());
            prefix = match self.names.get(&key) {
                Some(index) => *index,
                None => {
                    let index = next_index(self.names.len() + 1)?;
                    let text = serde_json::to_string(component).expect("strings serialize");
                    writeln!(
                        self.out,
                        "{{\"in\":{index},\"str\":{{\"pre\":{prefix},\"str\":{text}}}}}"
                    )
                    .expect("writing to a String");
                    self.names.insert(key, index);
                    index
                }
            };
        }
        Ok(prefix)
    }

    fn level(&mut self, level: &Level) -> Result<u32, WriteError> {
        let key = match level {
            Level::Zero => return Ok(0),
            Level::Succ(l) => LevelKey::Succ(self.level(l)?),
            Level::Max(l, r) => LevelKey::Max(self.level(l)?, self.level(r)?),
            Level::IMax(l, r) => LevelKey::IMax(self.level(l)?, self.level(r)?),
            Level::Param(name) => LevelKey::Param(self.name(std::slice::from_ref(name))?),
        };
        if let Some(index) = self.levels.get(&key) {
            return Ok(*index);
        }
        let index = next_index(self.levels.len() + 1)?;
        let line = match &key {
            LevelKey::Succ(l) => format!("{{\"il\":{index},\"succ\":{l}}}"),
            LevelKey::Max(l, r) => format!("{{\"il\":{index},\"max\":[{l},{r}]}}"),
            LevelKey::IMax(l, r) => format!("{{\"il\":{index},\"imax\":[{l},{r}]}}"),
            LevelKey::Param(n) => format!("{{\"il\":{index},\"param\":{n}}}"),
        };
        self.out.push_str(&line);
        self.out.push('\n');
        self.levels.insert(key, index);
        Ok(index)
    }

    /// The name indices of `params`, each also written as a `param` level, which nanoda
    /// requires before a declaration lists it.
    fn params(&mut self, params: &[String]) -> Result<Vec<u32>, WriteError> {
        params
            .iter()
            .map(|param| {
                self.level(&Level::Param(param.clone()))?;
                self.name(std::slice::from_ref(param))
            })
            .collect()
    }

    /// Write the rows of `arena` and return the expression index of its root.
    fn arena(&mut self, arena: &Arena) -> Result<u32, WriteError> {
        let mut index_of: Vec<u32> = Vec::with_capacity(arena.rows().len());
        for row in arena.rows() {
            let e = |r: &crate::Ref| index_of[r.index()];
            let key = match row {
                Row::BVar(i) => ExprKey::BVar(
                    u16::try_from(*i).map_err(|_| WriteError::BVarTooLarge { index: *i })?,
                ),
                Row::Sort(level) => ExprKey::Sort(self.level(level)?),
                Row::Const(import, levels) => {
                    let cid = arena.import(*import);
                    if let Some(env) = &self.exact
                        && !env.contains(cid)
                    {
                        return Err(WriteError::NotInEnvironment { cid: *cid });
                    }
                    let name = decl_of(self.arenas, cid)?.name.components().to_vec();
                    let name = self.name(&name)?;
                    let levels = levels
                        .iter()
                        .map(|l| self.level(l))
                        .collect::<Result<_, _>>()?;
                    ExprKey::Const(name, levels)
                }
                Row::App(f, a) => ExprKey::App(e(f), e(a)),
                Row::Lam(t, b) => ExprKey::Lam(e(t), e(b)),
                Row::Pi(t, b) => ExprKey::Pi(e(t), e(b)),
            };
            let index = self.expr(key)?;
            index_of.push(index);
        }
        Ok(index_of[arena.root().index()])
    }

    fn expr(&mut self, key: ExprKey) -> Result<u32, WriteError> {
        if let Some(index) = self.exprs.get(&key) {
            return Ok(*index);
        }
        let binder = match key {
            ExprKey::Lam(..) | ExprKey::Pi(..) => self.name(&[BINDER_NAME.to_owned()])?,
            _ => 0,
        };
        let index = next_index(self.exprs.len())?;
        let line = match &key {
            ExprKey::BVar(i) => format!("{{\"bvar\":{i},\"ie\":{index}}}"),
            ExprKey::Sort(l) => format!("{{\"ie\":{index},\"sort\":{l}}}"),
            ExprKey::Const(name, levels) => format!(
                "{{\"const\":{{\"name\":{name},\"us\":{}}},\"ie\":{index}}}",
                json_list(levels)
            ),
            ExprKey::App(f, a) => format!("{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{index}}}"),
            ExprKey::Lam(t, b) => format!(
                "{{\"ie\":{index},\"lam\":{{\"binderInfo\":\"default\",\"body\":{b},\"name\":{binder},\"type\":{t}}}}}"
            ),
            ExprKey::Pi(t, b) => format!(
                "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{b},\"name\":{binder},\"type\":{t}}},\"ie\":{index}}}"
            ),
        };
        self.out.push_str(&line);
        self.out.push('\n');
        self.exprs.insert(key, index);
        Ok(index)
    }
}

fn next_index(count: usize) -> Result<u32, WriteError> {
    u32::try_from(count)
        .ok()
        .filter(|index| *index <= MAX_INDEX)
        .ok_or(WriteError::TooLarge)
}

/// Why an environment could not be written.
#[derive(Debug)]
#[non_exhaustive]
pub enum WriteError {
    /// An arena needed for a declaration or a constant's name is not in the map.
    MissingArena {
        /// Its CID.
        cid: Link,
    },
    /// A declaration or constant names an arena without `decl`.
    NotADecl {
        /// Its CID.
        cid: Link,
    },
    /// [`write_ndjson`]: a constant imports a declaration that is not written, by CID.
    NotInEnvironment {
        /// The import's CID.
        cid: Link,
    },
    /// Two declarations (or a declaration and the claim) share a name.
    DuplicateName {
        /// The name.
        name: Name,
    },
    /// nanoda stores de Bruijn indices in 16 bits.
    BVarTooLarge {
        /// The index.
        index: u32,
    },
    /// More than 2^31 names, levels or expressions.
    TooLarge,
}

impl fmt::Display for WriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WriteError::MissingArena { cid } => write!(f, "arena {cid} is not available"),
            WriteError::NotADecl { cid } => write!(f, "arena {cid} is not a declaration arena"),
            WriteError::NotInEnvironment { cid } => {
                write!(f, "the environment does not declare the import {cid}")
            }
            WriteError::DuplicateName { name } => write!(f, "two declarations are named {name}"),
            WriteError::BVarTooLarge { index } => {
                write!(
                    f,
                    "de Bruijn index {index} exceeds the kernel's 16-bit limit"
                )
            }
            WriteError::TooLarge => write!(f, "more than 2^31 names, levels or expressions"),
        }
    }
}

impl std::error::Error for WriteError {}

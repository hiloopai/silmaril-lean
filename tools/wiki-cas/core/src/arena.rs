//! The parts of an `arenaV1` this crate reads: its `imports` and its `decl` header.
//!
//! `wiki-arena` owns the arena profile (rows, references, canonical construction). Here an arena
//! is checked only as far as closure walking and admission need: exact `$type`, the closed
//! top-level field set, `imports` as record links, `rows` a list, `root` a positive reference,
//! and the optional `decl` header.

use std::collections::BTreeMap;

use covalence_lib_dasl::Value;

use crate::codec::{At, SchemaError};
use crate::link::{Link, LinkKind, record_link};

/// The `$type` of a syntax arena.
pub const ARENA_TYPE: &str = "inc.compsci.covalence.wiki.arenaV1";

const RECORD: &str = "arenaV1";

/// How a declaration arena enters a theory or a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeclKind {
    /// `"axiom"`: a theory primitive.
    Axiom,
    /// `"theorem"`: a lemma. Its root is the lemma claim's sentence, and a check that uses it
    /// assumes that claim.
    Theorem,
}

/// An arena's `decl`: `{"kind", "name": [string...], "levelParams": [string...]}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclHeader {
    /// Axiom or theorem.
    pub kind: DeclKind,
    /// The Lean name's components.
    pub name: Vec<String>,
    /// Universe parameter names, in order.
    pub level_params: Vec<String>,
}

/// An arena's imports and declaration header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArenaView {
    /// Imported declaration arenas; `ImportId` `i` is `imports[i - 1]`.
    pub imports: Vec<Link>,
    /// The declaration header, for declaration arenas.
    pub decl: Option<DeclHeader>,
}

impl ArenaView {
    /// Read an arena's header without taking ownership of its rows.
    pub fn from_value(value: &Value) -> Result<ArenaView, SchemaError> {
        let top = At::new(RECORD, "");
        let Value::Map(map) = value else {
            return Err(SchemaError::NotMap {
                record: RECORD,
                field: String::new(),
            });
        };
        match map.get("$type") {
            Some(Value::String(ty)) if ty == ARENA_TYPE => {}
            Some(Value::String(ty)) => {
                return Err(SchemaError::WrongType {
                    expected: ARENA_TYPE,
                    actual: Some(ty.clone()),
                });
            }
            _ => {
                return Err(SchemaError::WrongType {
                    expected: ARENA_TYPE,
                    actual: None,
                });
            }
        }
        if let Some(key) = map
            .keys()
            .find(|key| !matches!(key.as_str(), "$type" | "imports" | "rows" | "root" | "decl"))
        {
            return Err(SchemaError::Unknown {
                record: RECORD,
                field: key.clone(),
            });
        }
        let field = |key: &str| -> Result<&Value, SchemaError> {
            match map.get(key) {
                None => Err(SchemaError::Missing {
                    record: RECORD,
                    field: key.into(),
                }),
                Some(Value::Null) => Err(SchemaError::Null {
                    record: RECORD,
                    field: key.into(),
                }),
                Some(value) => Ok(value),
            }
        };
        let imports_at = top.child("imports");
        let imports = match field("imports")? {
            Value::List(items) => items
                .iter()
                .enumerate()
                .map(|(index, item)| imports_at.item(index).link(item.clone(), LinkKind::Record))
                .collect::<Result<Vec<_>, _>>()?,
            _ => return Err(imports_at.shape("a list")),
        };
        if !matches!(field("rows")?, Value::List(_)) {
            return Err(top.child("rows").shape("a list"));
        }
        match field("root")? {
            Value::Integer(1..) => {}
            Value::Integer(_) => return Err(top.child("root").invalid("references are one-based")),
            _ => return Err(top.child("root").shape("an integer")),
        }
        let decl = match map.get("decl") {
            None => None,
            Some(value) => Some(read_decl(&top.child("decl"), value)?),
        };
        Ok(ArenaView { imports, decl })
    }
}

fn read_decl(at: &At, value: &Value) -> Result<DeclHeader, SchemaError> {
    let mut fields = at.map(value.clone())?;
    let (kind_at, kind) = fields.value("kind")?;
    let kind = match kind_at.string(kind)?.as_str() {
        "axiom" => DeclKind::Axiom,
        "theorem" => DeclKind::Theorem,
        _ => return Err(kind_at.invalid("must be \"axiom\" or \"theorem\"")),
    };
    let strings = |at: &At, value: Value, nonempty: bool| -> Result<Vec<String>, SchemaError> {
        at.list(value)?
            .into_iter()
            .enumerate()
            .map(|(index, item)| {
                let at = at.item(index);
                if nonempty {
                    at.nonempty(item)
                } else {
                    at.string(item)
                }
            })
            .collect()
    };
    let (name_at, name) = fields.value("name")?;
    let name = strings(&name_at, name, true)?;
    if name.is_empty() {
        return Err(name_at.invalid("must have at least one component"));
    }
    let (params_at, params) = fields.value("levelParams")?;
    let level_params = strings(&params_at, params, true)?;
    fields.finish()?;
    Ok(DeclHeader {
        kind,
        name,
        level_params,
    })
}

/// The sentence a theorem declaration arena states: the same arena without `decl`. A check that
/// uses the declaration assumes the claim of this sentence in its theory.
pub fn theorem_sentence(decl_arena: &Value) -> Result<Link, SchemaError> {
    let view = ArenaView::from_value(decl_arena)?;
    let (
        Some(DeclHeader {
            kind: DeclKind::Theorem,
            ..
        }),
        Value::Map(map),
    ) = (&view.decl, decl_arena)
    else {
        return Err(At::new(RECORD, "decl").invalid("is not a theorem declaration"));
    };
    let sentence: BTreeMap<String, Value> = map
        .iter()
        .filter(|(key, _)| key.as_str() != "decl")
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect();
    let bytes = Value::Map(sentence)
        .encode()
        .map_err(|_| At::new(RECORD, "").invalid("nests deeper than DRISL allows"))?;
    Ok(record_link(&bytes))
}

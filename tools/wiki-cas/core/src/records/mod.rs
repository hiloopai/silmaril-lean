//! Typed wiki records. Each is a closed DRISL map with an exact `$type` under
//! [`NAMESPACE`](crate::NAMESPACE); field names are camelCase and optional fields are omitted.

mod epoch;
mod evidence;
mod logic;
mod snapshot;

use std::fmt;

use covalence_lib_dasl::Value;

pub use epoch::{CertificateV1, CheckerV1, CorpusV1, StateV1, TransitionV1, UpgradeV1};
pub use evidence::{CheckConfig, CheckReport, CheckV1, IssuerV1, JudgmentV1, Outcome, PolicyV1};
pub use logic::{ClaimV1, ImportResolver, LogicV1, TheoryError, TheoryV1, WitnessV1};
pub use snapshot::{
    AdmittedEntry, Alias, AliasesV1, Binder, BinderInfo, ImportReceiptV1, ImporterProfile,
    ObjectFormat, SnapshotV1, SourceRevision,
};

use crate::arena::ARENA_TYPE;
use crate::codec::{DecodeError, SchemaError, decode_canonical};
use crate::link::{Link, record_link};

/// The full `$type` of a wiki record named `$name`.
macro_rules! wiki_type {
    ($name:literal) => {
        concat!("inc.compsci.covalence.wiki.", $name)
    };
}
pub(crate) use wiki_type;

/// A typed wiki record with a strict decoder and canonical encoder.
///
/// [`Record::encode`] first decodes its own value again, so a record that encodes is one this
/// crate's decoder accepts: values outside the profile (for example a raw link where a record
/// link is required) fail with the same [`SchemaError`] decoding would report.
pub trait Record: Sized + Clone + PartialEq + fmt::Debug {
    /// The short name, such as `claimV1`.
    const NAME: &'static str;
    /// The full `$type`.
    const TYPE: &'static str;

    /// The DASL value, with `$type`.
    fn to_value(&self) -> Result<Value, SchemaError>;

    /// Read a value, enforcing the closed field set and every field rule.
    fn from_value(value: Value) -> Result<Self, SchemaError>;

    /// The links this record holds, with what each must name.
    fn edges(&self) -> Vec<Edge>;

    /// The canonical DRISL bytes.
    fn encode(&self) -> Result<Vec<u8>, SchemaError> {
        let value = self.to_value()?;
        let checked = Self::from_value(value.clone())?;
        debug_assert_eq!(&checked, self, "{} does not round-trip", Self::NAME);
        Ok(value
            .encode()
            .expect("records nest a few levels deep and encode into a Vec"))
    }

    /// The record's link: BLAKE3 over [`Record::encode`].
    fn cid(&self) -> Result<Link, SchemaError> {
        Ok(record_link(&self.encode()?))
    }

    /// Decode canonical DRISL bytes as this record.
    fn decode(bytes: &[u8]) -> Result<Self, DecodeError> {
        Ok(Self::from_value(decode_canonical(bytes)?)?)
    }
}

/// What a link must name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expect {
    /// A raw blob.
    Raw,
    /// A record with this `$type`.
    Record(&'static str),
    /// An `arenaV1` with a `decl` (a theory axiom or a lemma's declaration).
    DeclArena,
    /// An `arenaV1` without `decl` (a sentence or a proof term).
    TermArena,
    /// A block of another profile (the source index and projected tree of an import receipt):
    /// named, but neither fetched nor retained by this profile's closure.
    External,
}

impl Expect {
    /// Whether a block of `kind` satisfies this expectation.
    pub fn admits(&self, kind: &BlockKind) -> bool {
        match (self, kind) {
            (Expect::Raw, BlockKind::Raw) => true,
            (Expect::Record(expected), BlockKind::Record(actual)) => expected == actual,
            (Expect::DeclArena, BlockKind::Arena { decl }) => *decl,
            (Expect::TermArena, BlockKind::Arena { decl }) => !*decl,
            _ => false,
        }
    }

    /// A lowercase token naming the expected kind, as [`BlockKind::token`] names blocks (the
    /// hosted staging decoder's kind syntax). `None` for [`Expect::External`].
    pub fn token(&self) -> Option<String> {
        Some(match self {
            Expect::Raw => BlockKind::Raw.token(),
            Expect::Record(ty) => BlockKind::Record(ty).token(),
            Expect::DeclArena => BlockKind::Arena { decl: true }.token(),
            Expect::TermArena => BlockKind::Arena { decl: false }.token(),
            Expect::External => return None,
        })
    }
}

impl fmt::Display for Expect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expect::Raw => f.write_str("a raw blob"),
            Expect::Record(ty) => write!(f, "a {ty} record"),
            Expect::DeclArena => f.write_str("a declaration arena"),
            Expect::TermArena => f.write_str("a term arena (no decl)"),
            Expect::External => f.write_str("an external block"),
        }
    }
}

/// A link held by a record, and what it must name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Edge {
    /// The link.
    pub link: Link,
    /// What it must name.
    pub expect: Expect,
}

impl Edge {
    pub(crate) fn record<R: Record>(link: Link) -> Edge {
        Edge {
            link,
            expect: Expect::Record(R::TYPE),
        }
    }

    pub(crate) fn raw(link: Link) -> Edge {
        Edge {
            link,
            expect: Expect::Raw,
        }
    }

    pub(crate) fn decl(link: Link) -> Edge {
        Edge {
            link,
            expect: Expect::DeclArena,
        }
    }

    pub(crate) fn term(link: Link) -> Edge {
        Edge {
            link,
            expect: Expect::TermArena,
        }
    }

    pub(crate) fn external(link: Link) -> Edge {
        Edge {
            link,
            expect: Expect::External,
        }
    }
}

/// What a verified block turned out to be.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BlockKind {
    /// A raw blob.
    Raw,
    /// A valid wiki record of this `$type`.
    Record(&'static str),
    /// An `arenaV1` header (imports and declaration) that this crate checked; its rows are
    /// `wiki-arena`'s to validate.
    Arena {
        /// Whether it has a `decl`.
        decl: bool,
    },
    /// A canonical DRISL map whose `$type` is not a wiki type. It has no edges this profile
    /// follows, and satisfies no expectation.
    Foreign(String),
}

impl BlockKind {
    /// A lowercase token: `raw`, `wiki.claimv1`, `wiki.arenav1.decl`, `wiki.arenav1.term`, or
    /// `foreign` (at most 64 bytes of `[a-z0-9._-]`).
    pub fn token(&self) -> String {
        match self {
            BlockKind::Raw => "raw".into(),
            BlockKind::Record(ty) => format!(
                "wiki.{}",
                ty.trim_start_matches(crate::NAMESPACE).to_ascii_lowercase()
            ),
            BlockKind::Arena { decl: true } => "wiki.arenav1.decl".into(),
            BlockKind::Arena { decl: false } => "wiki.arenav1.term".into(),
            BlockKind::Foreign(_) => "foreign".into(),
        }
    }
}

impl fmt::Display for BlockKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BlockKind::Raw => f.write_str("a raw blob"),
            BlockKind::Record(ty) => write!(f, "a {ty} record"),
            BlockKind::Arena { decl: true } => f.write_str("a declaration arena"),
            BlockKind::Arena { decl: false } => f.write_str("a term arena"),
            BlockKind::Foreign(ty) => write!(f, "a foreign record {ty:?}"),
        }
    }
}

/// A canonical block's kind and edges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// What the block is.
    pub kind: BlockKind,
    /// Its links, in field order.
    pub edges: Vec<Edge>,
}

/// The kind and edges of a decoded DRISL value: a wiki record (validated in full), an arena
/// header, or a foreign map. Values that are not maps with a string `$type`, and wiki records
/// that break their schema, are errors.
pub fn value_shape(value: Value) -> Result<Shape, SchemaError> {
    let ty = match &value {
        Value::Map(map) => match map.get("$type") {
            Some(Value::String(ty)) => ty.clone(),
            _ => {
                return Err(SchemaError::WrongType {
                    expected: "a wiki $type",
                    actual: None,
                });
            }
        },
        _ => {
            return Err(SchemaError::NotMap {
                record: "block",
                field: String::new(),
            });
        }
    };
    macro_rules! dispatch {
        ($($record:ty),* $(,)?) => {
            $(if ty == <$record>::TYPE {
                let record = <$record>::from_value(value)?;
                return Ok(Shape { kind: BlockKind::Record(<$record>::TYPE), edges: record.edges() });
            })*
        };
    }
    dispatch!(
        LogicV1,
        TheoryV1,
        ClaimV1,
        WitnessV1,
        StateV1,
        CorpusV1,
        CheckerV1,
        CheckV1,
        IssuerV1,
        JudgmentV1,
        PolicyV1,
        UpgradeV1,
        CertificateV1,
        TransitionV1,
        SnapshotV1,
        ImportReceiptV1,
        AliasesV1,
    );
    if ty == ARENA_TYPE {
        let arena = crate::arena::ArenaView::from_value(&value)?;
        return Ok(Shape {
            kind: BlockKind::Arena {
                decl: arena.decl.is_some(),
            },
            edges: arena.imports.iter().copied().map(Edge::decl).collect(),
        });
    }
    Ok(Shape {
        kind: BlockKind::Foreign(ty),
        edges: Vec::new(),
    })
}

/// The kind a DRISL value claims to be by its `$type` (and, for arenas, whether it has a
/// `decl`), without validating any fields. For error reports.
pub(crate) fn claimed_kind(value: &Value) -> BlockKind {
    let Value::Map(map) = value else {
        return BlockKind::Foreign("(not a map)".into());
    };
    let Some(Value::String(ty)) = map.get("$type") else {
        return BlockKind::Foreign("(no $type)".into());
    };
    if ty == ARENA_TYPE {
        return BlockKind::Arena {
            decl: map.contains_key("decl"),
        };
    }
    const TYPES: [&str; 17] = [
        LogicV1::TYPE,
        TheoryV1::TYPE,
        ClaimV1::TYPE,
        WitnessV1::TYPE,
        StateV1::TYPE,
        CorpusV1::TYPE,
        CheckerV1::TYPE,
        CheckV1::TYPE,
        IssuerV1::TYPE,
        JudgmentV1::TYPE,
        PolicyV1::TYPE,
        UpgradeV1::TYPE,
        CertificateV1::TYPE,
        TransitionV1::TYPE,
        SnapshotV1::TYPE,
        ImportReceiptV1::TYPE,
        AliasesV1::TYPE,
    ];
    match TYPES.into_iter().find(|known| known == ty) {
        Some(known) => BlockKind::Record(known),
        None => BlockKind::Foreign(ty.clone()),
    }
}

//! A typed facade over a Covalence CAS: put records, get them back checked.
//!
//! Every read goes through [`GetExt::get_fact`] (the bytes hash to the link), then the link's
//! format is checked against the profile, then DRISL must be canonical, then the `$type` and
//! schema must match. Each failure keeps its cause and maps to one [`Fault`].

use std::fmt;

use covalence_cas_trait::{Error as CasError, Get, GetExt, Put};
use covalence_lib_cid::{Blake3, Cid, Fact, Format, Multicodec, Packed32};
use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;

use crate::arena::ArenaView;
use crate::codec::{DecodeError, SchemaError, decode_canonical};
use crate::link::{Link, LinkKind};
use crate::records::{BlockKind, Expect, ImportResolver, Record, Shape, claimed_kind, value_shape};

/// The class of a failed read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Fault {
    /// The store has no bytes for the link. Retryable elsewhere; never a verdict.
    Missing,
    /// The store returned bytes that do not hash to the link.
    Corrupt,
    /// The store failed.
    Unavailable,
    /// The bytes hash correctly but are not a valid block of the profile.
    Malformed,
    /// A valid block of another kind than expected.
    WrongType,
}

/// Why a read failed.
#[derive(Debug, thiserror::Error)]
pub enum GetError {
    /// The store has no bytes for the link.
    #[error("{link}: missing")]
    Missing {
        /// The link.
        link: Link,
    },
    /// The store's bytes do not match the link.
    #[error("{link}: stored bytes do not match the link")]
    Corrupt {
        /// The link.
        link: Link,
        /// The failed check.
        #[source]
        source: CasError,
    },
    /// The store failed.
    #[error("{link}: store failed")]
    Unavailable {
        /// The link.
        link: Link,
        /// The store's error.
        #[source]
        source: CasError,
    },
    /// The link is not a BLAKE3 record or raw link.
    #[error("{link}: not a link of this profile (BLAKE3 DRISL or raw)")]
    Unsupported {
        /// The link.
        link: Link,
    },
    /// The bytes are not one canonical DRISL value.
    #[error("{link}: not canonical DRISL")]
    Malformed {
        /// The link.
        link: Link,
        /// The decoding error.
        #[source]
        source: DecodeError,
    },
    /// The block has the expected `$type` (or is an arena) but breaks its schema.
    #[error("{link}: invalid {record}")]
    Schema {
        /// The link.
        link: Link,
        /// The record type.
        record: &'static str,
        /// The rule broken.
        #[source]
        source: SchemaError,
    },
    /// The block is valid but of another kind.
    #[error("{link}: expected {expected}, found {actual}")]
    WrongType {
        /// The link.
        link: Link,
        /// What was expected.
        expected: Expect,
        /// What it is.
        actual: BlockKind,
    },
}

impl GetError {
    /// The class of failure.
    pub fn fault(&self) -> Fault {
        match self {
            GetError::Missing { .. } => Fault::Missing,
            GetError::Corrupt { .. } => Fault::Corrupt,
            GetError::Unavailable { .. } => Fault::Unavailable,
            GetError::Unsupported { .. } | GetError::Malformed { .. } | GetError::Schema { .. } => {
                Fault::Malformed
            }
            GetError::WrongType { .. } => Fault::WrongType,
        }
    }

    /// The link that failed.
    pub fn link(&self) -> Link {
        match self {
            GetError::Missing { link }
            | GetError::Corrupt { link, .. }
            | GetError::Unavailable { link, .. }
            | GetError::Unsupported { link }
            | GetError::Malformed { link, .. }
            | GetError::Schema { link, .. }
            | GetError::WrongType { link, .. } => *link,
        }
    }
}

/// Why a write failed.
#[derive(Debug, thiserror::Error)]
pub enum PutError {
    /// The record is outside its schema.
    #[error("record is invalid")]
    Schema(#[from] SchemaError),
    /// The value is not encodable DRISL (too deep).
    #[error("value cannot be encoded")]
    Encode(#[source] covalence_lib_dasl::Error),
    /// The store failed.
    #[error("store failed")]
    Store(#[source] CasError),
    /// The store keyed the bytes by another digest.
    #[error("store returned {actual} for {expected}")]
    Rekeyed {
        /// The link of the bytes.
        expected: Link,
        /// The key the store returned.
        actual: Cid,
    },
}

/// A typed facade over a CAS (`covalence_cas_trait::Cas`, or any `Get + Put`).
pub struct Store<C> {
    cas: C,
}

impl<C> fmt::Debug for Store<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Store").finish_non_exhaustive()
    }
}

impl<C: Get + Put> Store<C> {
    /// Wrap a store.
    pub fn new(cas: C) -> Store<C> {
        Store { cas }
    }

    /// The underlying store.
    pub fn cas(&self) -> &C {
        &self.cas
    }

    /// Put a record; returns its link.
    pub fn put<R: Record>(&self, record: &R) -> Result<Link, PutError> {
        self.put_bytes(record.encode()?, LinkKind::Record)
    }

    /// Put any DASL value as a canonical DRISL block (for example an arena built elsewhere).
    pub fn put_value(&self, value: &Value) -> Result<Link, PutError> {
        self.put_bytes(value.encode().map_err(PutError::Encode)?, LinkKind::Record)
    }

    /// Put a raw blob.
    pub fn put_raw(&self, bytes: impl Into<Bytes>) -> Result<Link, PutError> {
        self.put_bytes(bytes.into(), LinkKind::Raw)
    }

    fn put_bytes(&self, bytes: impl Into<Bytes>, kind: LinkKind) -> Result<Link, PutError> {
        let raw = Fact::<Blake3>::of(bytes.into());
        let digest = *raw.claim().digest();
        let fact = raw
            .widen::<Packed32>()
            .with_codec(kind.format().codec)
            .expect("a 32-byte BLAKE3 digest fits any codec");
        let expected = Link::new(kind.format(), &digest).expect("a BLAKE3 link of this profile");
        let key = self.cas.put_fact(fact).map_err(PutError::Store)?;
        if key.hash() != Multicodec::BLAKE3 || key.digest() != &digest[..] {
            return Err(PutError::Rekeyed {
                expected,
                actual: key,
            });
        }
        Ok(expected)
    }

    /// The verified bytes of a record or raw link.
    pub fn read(&self, link: &Link) -> Result<Bytes, GetError> {
        let format = link.format();
        if format != Format::DRISL_BLAKE3 && format != Format::BLAKE3 {
            return Err(GetError::Unsupported { link: *link });
        }
        match self.cas.get_fact(&Cid::from(*link)) {
            Ok(Some(fact)) => Ok(fact.bytes().clone()),
            Ok(None) => Err(GetError::Missing { link: *link }),
            Err(source @ (CasError::Check { .. } | CasError::Mismatch)) => Err(GetError::Corrupt {
                link: *link,
                source,
            }),
            Err(source) => Err(GetError::Unavailable {
                link: *link,
                source,
            }),
        }
    }

    /// A raw blob.
    pub fn get_raw(&self, link: &Link) -> Result<Bytes, GetError> {
        if !LinkKind::Raw.admits(link) {
            return Err(self.wrong_kind(link, Expect::Raw));
        }
        self.read(link)
    }

    /// A canonical DRISL value expected to be `expected`.
    fn drisl(&self, link: &Link, expected: Expect) -> Result<Value, GetError> {
        if !LinkKind::Record.admits(link) {
            return Err(self.wrong_kind(link, expected));
        }
        let bytes = self.read(link)?;
        decode_canonical(&bytes).map_err(|source| GetError::Malformed {
            link: *link,
            source,
        })
    }

    /// A record of type `R`.
    pub fn get<R: Record>(&self, link: &Link) -> Result<R, GetError> {
        let expected = Expect::Record(R::TYPE);
        let value = self.drisl(link, expected)?;
        let actual = claimed_kind(&value);
        if actual != BlockKind::Record(R::TYPE) {
            return Err(GetError::WrongType {
                link: *link,
                expected,
                actual,
            });
        }
        R::from_value(value).map_err(|source| GetError::Schema {
            link: *link,
            record: R::NAME,
            source,
        })
    }

    /// An arena's value and header, checked against `expect` ([`Expect::DeclArena`] or
    /// [`Expect::TermArena`]).
    pub fn get_arena(&self, link: &Link, expect: Expect) -> Result<(Value, ArenaView), GetError> {
        if !LinkKind::Record.admits(link) {
            return Err(self.wrong_kind(link, expect));
        }
        arena_of(link, &self.read(link)?, expect)
    }

    /// Any block's size, kind and edges, validated as far as this profile knows its type.
    pub fn get_shape(&self, link: &Link) -> Result<(u64, Shape), GetError> {
        let bytes = self.read(link)?;
        let size = bytes.len() as u64;
        if LinkKind::Raw.admits(link) {
            return Ok((
                size,
                Shape {
                    kind: BlockKind::Raw,
                    edges: Vec::new(),
                },
            ));
        }
        let value = decode_canonical(&bytes).map_err(|source| GetError::Malformed {
            link: *link,
            source,
        })?;
        let record = match claimed_kind(&value) {
            BlockKind::Record(ty) => ty.trim_start_matches(crate::NAMESPACE),
            _ => "arenaV1",
        };
        let shape = value_shape(value).map_err(|source| GetError::Schema {
            link: *link,
            record,
            source,
        })?;
        Ok((size, shape))
    }

    fn wrong_kind(&self, link: &Link, expected: Expect) -> GetError {
        match link.format() {
            format if format == Format::BLAKE3 => GetError::WrongType {
                link: *link,
                expected,
                actual: BlockKind::Raw,
            },
            format if format == Format::DRISL_BLAKE3 => GetError::WrongType {
                link: *link,
                expected,
                actual: BlockKind::Foreign("(a DRISL block)".into()),
            },
            _ => GetError::Unsupported { link: *link },
        }
    }
}

/// Decode `bytes`, already known to be the block at `link`, as an arena checked against
/// `expect` ([`Expect::DeclArena`] or [`Expect::TermArena`]).
pub(crate) fn arena_of(
    link: &Link,
    bytes: &[u8],
    expect: Expect,
) -> Result<(Value, ArenaView), GetError> {
    let value = decode_canonical(bytes).map_err(|source| GetError::Malformed {
        link: *link,
        source,
    })?;
    let actual = claimed_kind(&value);
    if !matches!(actual, BlockKind::Arena { .. }) {
        return Err(GetError::WrongType {
            link: *link,
            expected: expect,
            actual,
        });
    }
    let view = ArenaView::from_value(&value).map_err(|source| GetError::Schema {
        link: *link,
        record: "arenaV1",
        source,
    })?;
    let kind = BlockKind::Arena {
        decl: view.decl.is_some(),
    };
    if !expect.admits(&kind) {
        return Err(GetError::WrongType {
            link: *link,
            expected: expect,
            actual: kind,
        });
    }
    Ok((value, view))
}

/// A store reports a declaration arena's imports (and fails on anything that is not one).
impl<C: Get + Put> ImportResolver for Store<C> {
    type Error = GetError;

    fn imports(&self, decl: &Link) -> Result<Vec<Link>, GetError> {
        Ok(self.get_arena(decl, Expect::DeclArena)?.1.imports)
    }
}

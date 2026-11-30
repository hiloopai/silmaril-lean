//! Resolving arenas by CID, with checked CIDs and retryable misses.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use covalence_lib_cid::{Bdasl, Cid, Codec, HashFn};
use covalence_lib_data::Bytes;

use crate::arena::{Arena, ArenaError, Link};

/// A store error, kept as the cause of [`ResolveError::Store`].
pub type StoreError = Box<dyn std::error::Error + Send + Sync>;

/// Where arena bytes come from.
pub trait Resolver {
    /// The bytes stored under `cid`, `Ok(None)` if they are not available (yet).
    fn get(&self, cid: &Link) -> Result<Option<Bytes>, StoreError>;
}

impl Resolver for BTreeMap<Link, Bytes> {
    fn get(&self, cid: &Link) -> Result<Option<Bytes>, StoreError> {
        Ok(BTreeMap::get(self, cid).cloned())
    }
}

/// Fetch `cid`, check that the bytes hash to it, and decode them as an arena.
pub fn resolve_arena(
    resolver: &(impl Resolver + ?Sized),
    cid: &Link,
) -> Result<Arena, ResolveError> {
    match fetch(resolver, cid)? {
        Some(arena) => Ok(arena),
        None => Err(ResolveError::Unresolved {
            missing: vec![*cid],
        }),
    }
}

fn fetch(resolver: &(impl Resolver + ?Sized), cid: &Link) -> Result<Option<Arena>, ResolveError> {
    let hash = HashFn::from_code(cid.hash()).expect("BDASL CIDs have a DASL hash");
    if Codec::from_code(cid.codec()) != Some(Codec::Drisl) {
        return Err(ResolveError::NotDrisl { cid: *cid });
    }
    let Some(bytes) = resolver
        .get(cid)
        .map_err(|source| ResolveError::Store { cid: *cid, source })?
    else {
        return Ok(None);
    };
    let actual = Cid::<Bdasl>::of(Codec::Drisl, hash, &bytes);
    if actual != *cid {
        return Err(ResolveError::CidMismatch { cid: *cid, actual });
    }
    Arena::decode(&bytes)
        .map(Some)
        .map_err(|source| ResolveError::Invalid { cid: *cid, source })
}

/// Arenas and every declaration arena they import, transitively, all checked.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Closure {
    arenas: BTreeMap<Link, Arena>,
}

impl Closure {
    /// Resolve `roots` and their imports. Every import must be a declaration arena.
    ///
    /// Visits CIDs in ascending order, so the first error is deterministic. Store, CID and
    /// decoding errors stop the walk; missing CIDs are collected and reported together.
    pub fn resolve(
        resolver: &(impl Resolver + ?Sized),
        roots: impl IntoIterator<Item = Link>,
    ) -> Result<Closure, ResolveError> {
        let mut pending: BTreeSet<Link> = roots.into_iter().collect();
        let mut arenas = BTreeMap::new();
        let mut missing = BTreeSet::new();
        let mut imported: BTreeMap<Link, Link> = BTreeMap::new();
        while let Some(cid) = pending.pop_first() {
            let Some(arena) = fetch(resolver, &cid)? else {
                missing.insert(cid);
                continue;
            };
            for import in arena.imports() {
                imported.entry(*import).or_insert(cid);
                if !arenas.contains_key(import) && !missing.contains(import) {
                    pending.insert(*import);
                }
            }
            arenas.insert(cid, arena);
        }
        if !missing.is_empty() {
            return Err(ResolveError::Unresolved {
                missing: missing.into_iter().collect(),
            });
        }
        for (import, importer) in imported {
            if arenas[&import].decl().is_none() {
                return Err(ResolveError::NotADecl {
                    cid: import,
                    importer,
                });
            }
        }
        Ok(Closure { arenas })
    }

    /// The arena `cid`, if it is in the closure.
    pub fn get(&self, cid: &Link) -> Option<&Arena> {
        self.arenas.get(cid)
    }

    /// Every arena, by CID.
    pub fn arenas(&self) -> &BTreeMap<Link, Arena> {
        &self.arenas
    }
}

/// Why an arena could not be resolved.
#[derive(Debug)]
#[non_exhaustive]
pub enum ResolveError {
    /// Bytes for these CIDs are not available. Retryable: this is never a verdict.
    Unresolved {
        /// The missing CIDs, sorted.
        missing: Vec<Link>,
    },
    /// The store failed. Retryable.
    Store {
        /// The CID being fetched.
        cid: Link,
        /// The store's error.
        source: StoreError,
    },
    /// The store returned bytes that do not hash to the CID. Retryable from another source.
    CidMismatch {
        /// The CID asked for.
        cid: Link,
        /// The CID of the bytes returned.
        actual: Link,
    },
    /// The CID's codec is not DRISL, so it cannot name an arena.
    NotDrisl {
        /// The CID.
        cid: Link,
    },
    /// The bytes are not a valid arena.
    Invalid {
        /// The CID.
        cid: Link,
        /// Why.
        source: ArenaError,
    },
    /// An imported arena has no `decl`.
    NotADecl {
        /// The imported arena.
        cid: Link,
        /// An arena importing it.
        importer: Link,
    },
}

impl ResolveError {
    /// Whether trying again (with more or other bytes) could succeed.
    pub fn is_retryable(&self) -> bool {
        matches!(
            self,
            ResolveError::Unresolved { .. }
                | ResolveError::Store { .. }
                | ResolveError::CidMismatch { .. }
        )
    }
}

impl fmt::Display for ResolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ResolveError::Unresolved { missing } => {
                write!(f, "unresolved: no bytes for")?;
                for cid in missing {
                    write!(f, " {cid}")?;
                }
                Ok(())
            }
            ResolveError::Store { cid, .. } => write!(f, "store failed fetching {cid}"),
            ResolveError::CidMismatch { cid, actual } => {
                write!(f, "bytes fetched for {cid} hash to {actual}")
            }
            ResolveError::NotDrisl { cid } => write!(f, "{cid} is not a DRISL CID"),
            ResolveError::Invalid { cid, source } => write!(f, "arena {cid} is invalid: {source}"),
            ResolveError::NotADecl { cid, importer } => {
                write!(
                    f,
                    "{importer} imports {cid}, which is not a declaration arena"
                )
            }
        }
    }
}

impl std::error::Error for ResolveError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ResolveError::Store { source, .. } => Some(source.as_ref()),
            ResolveError::Invalid { source, .. } => Some(source),
            _ => None,
        }
    }
}

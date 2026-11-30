//! Storage-arena lifetimes over an in-memory block store: shared-cas-spec §3 item 6, "Storage
//! support" and "End-to-end fixture" ([`fixture`]).
//!
//! - **Blocks** are immutable and keyed by BLAKE3 CIDs. Raw (0x55) blocks are leaves; a DRISL
//!   (0x71) block links the tag-42 CIDs in it ([`links`]). [`MemoryStore::put`] hashes the bytes it
//!   stores, so the CID it returns names exactly them, and it rejects DRISL bytes that do not
//!   decode, so the links of every stored block are known. [`MemoryStore::get`] re-checks the
//!   bytes against the CID on every read.
//! - **Scopes** are nested lifetimes. Writing a block through a scope claims it, and writing a
//!   stored block claims it without rewriting it; [`MemoryStore::claim`] claims a stored block.
//!   A scope holds at most one claim per CID; any number of scopes may claim the same CID.
//!   [`MemoryStore::release`] drops one scope's claim and no other.
//! - **Close cascades.** [`MemoryStore::close`] closes the scope's open descendants first, each
//!   child before its parent, then the scope, and drops all their claims. A child's lifetime is
//!   nested in its parent's, as a sub-arena ends with an arena reset. Refusing instead would let one
//!   forgotten child hold its parent open forever, because this store has no lease expiry. A
//!   parent keeps a child's block by claiming it before the child closes.
//! - **Reads** keep the authority of the store: [`MemoryStore::get`] needs no scope and changes no
//!   claim.
//! - **Pins** stand in for published refs. [`MemoryStore::pin`] refuses a root unless its whole link
//!   closure is stored, and a pin retains that closure until [`MemoryStore::unpin`].
//! - **Collection** marks the link closures of every pin and of every claim an open scope holds,
//!   then reclaims the unmarked blocks. It never removes a marked block. [`MemoryStore::plan`]
//!   is the mark alone, as a dry run; [`MemoryStore::sweep`] applies a plan later and removes a
//!   block only if it still has the version the plan saw and is still unmarked, so a delayed delete
//!   cannot remove a block written again after an earlier reclamation. [`Backend::RetentionOnly`]
//!   marks the same way and reclaims nothing.
//!
//! - **Handles are store-bound.** Every store has an identity no other store in the process shares,
//!   even one made after it is dropped. A [`ScopeId`] and a [`CollectPlan`] carry the identity of
//!   the store that made them and cannot be built or edited outside this crate. A store refuses
//!   another store's scope with [`Error::ForeignScope`] and another store's plan with
//!   [`Error::ForeignPlan`], and changes nothing.
//!
//! Every operation takes one lock, so operations are linearizable. A failed operation changes
//! nothing.
#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod fixture;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::{
        Mutex, MutexGuard,
        atomic::{AtomicU64, Ordering},
    },
};

use covalence_lib_cid::{Bdasl, Cid, Codec, Fact, HashFn};
use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;

/// The CIDs a block links: none for raw bytes, and the tag-42 links of a DRISL value.
///
/// # Errors
///
/// The decode error if DRISL bytes are not exactly one DRISL value.
pub fn links(
    codec: Codec,
    bytes: &[u8],
) -> Result<BTreeSet<Cid<Bdasl>>, covalence_lib_dasl::Error> {
    match codec {
        Codec::Raw => Ok(BTreeSet::new()),
        Codec::Drisl => Ok(Value::decode(bytes)?.links().collect()),
    }
}

/// The identity of a [`MemoryStore`], unique in the process: no two stores share one, even if one
/// is dropped before the other is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct StoreId(u64);

impl StoreId {
    fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .expect("fewer than 2^64 stores are made in one process");
        StoreId(id)
    }
}

/// A storage scope: a nested lifetime that holds claims on blocks, bound to the store that opened
/// it. Never reused, and refused by every other store ([`Error::ForeignScope`]).
///
/// Its [`Debug`](fmt::Debug) form shows only its number in its store, which does not depend on
/// what other stores the process made.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeId {
    store: StoreId,
    id: u64,
}

impl fmt::Debug for ScopeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("ScopeId").field(&self.id).finish()
    }
}

/// The physical incarnation of a stored block. Writing a block that is not stored, including one
/// reclaimed earlier, gives it a fresh version; writing a stored block keeps its version.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version(u64);

/// The collection policy a store runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Collection reclaims every unmarked block.
    Collecting,
    /// Collection marks as [`Backend::Collecting`] does and reclaims nothing.
    RetentionOnly,
}

/// What a store can do, as it advertises it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capabilities {
    /// Whether collection physically removes blocks.
    pub reclaims: bool,
}

/// A root collection marks from.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Reason {
    /// The root pinned under this name.
    Pin(String),
    /// The blocks this open scope claims.
    Claim(ScopeId),
}

/// The marked blocks, by each root that reaches them: each reason's whole link closure, so a block
/// reached from several roots is listed under each.
pub type LiveByReason = BTreeMap<Reason, BTreeSet<Cid<Bdasl>>>;

/// The mark phase of a collection, as a dry run, bound to the store that made it: every other
/// store refuses to sweep it ([`Error::ForeignPlan`]). Read-only outside this crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollectPlan {
    store: StoreId,
    live_by_reason: LiveByReason,
    condemned: BTreeMap<Cid<Bdasl>, Version>,
}

impl CollectPlan {
    /// The marked blocks, by reason.
    pub fn live_by_reason(&self) -> &LiveByReason {
        &self.live_by_reason
    }

    /// The unmarked blocks, at the versions the mark saw.
    pub fn condemned(&self) -> &BTreeMap<Cid<Bdasl>, Version> {
        &self.condemned
    }
}

/// What a sweep did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollectReport {
    /// The blocks removed.
    pub reclaimed: BTreeSet<Cid<Bdasl>>,
    /// The blocks still stored.
    pub retained: BTreeSet<Cid<Bdasl>>,
    /// The blocks marked when the sweep ran, by reason.
    pub live_by_reason: LiveByReason,
}

/// An in-memory block store with storage scopes, pins and collection; see the [crate] docs.
#[derive(Debug)]
pub struct MemoryStore {
    id: StoreId,
    backend: Backend,
    state: Mutex<State>,
}

#[derive(Debug, Default)]
struct State {
    blocks: BTreeMap<Cid<Bdasl>, Block>,
    /// Open scopes only: closing removes a scope.
    scopes: BTreeMap<ScopeId, Scope>,
    pins: BTreeMap<String, Cid<Bdasl>>,
    next_scope: u64,
    last_version: u64,
}

#[derive(Debug)]
struct Block {
    bytes: Bytes,
    links: BTreeSet<Cid<Bdasl>>,
    version: Version,
}

#[derive(Debug, Default)]
struct Scope {
    parent: Option<ScopeId>,
    children: BTreeSet<ScopeId>,
    claims: BTreeSet<Cid<Bdasl>>,
}

impl MemoryStore {
    /// An empty store that runs `backend`'s collection policy, with a fresh identity.
    ///
    /// # Panics
    ///
    /// If the process has already made 2^64 stores.
    pub fn new(backend: Backend) -> Self {
        Self {
            id: StoreId::fresh(),
            backend,
            state: Mutex::default(),
        }
    }

    /// What this store can do.
    pub fn capabilities(&self) -> Capabilities {
        Capabilities {
            reclaims: self.backend == Backend::Collecting,
        }
    }

    /// Open a scope, nested in `parent` if given.
    ///
    /// # Errors
    ///
    /// - [`Error::ForeignScope`] if `parent` is another store's.
    /// - [`Error::ScopeNotOpen`] if `parent` is not open.
    pub fn open_scope(&self, parent: Option<ScopeId>) -> Result<ScopeId, Error> {
        if let Some(parent) = parent {
            self.own(parent)?;
        }
        let mut state = self.state();
        let id = ScopeId {
            store: self.id,
            id: state.next_scope,
        };
        if let Some(parent) = parent {
            state.scope(parent)?.children.insert(id);
        }
        state.next_scope += 1;
        state.scopes.insert(
            id,
            Scope {
                parent,
                ..Scope::default()
            },
        );
        Ok(id)
    }

    /// Store `bytes` as a `codec` block through `scope`, which claims it, and return its BLAKE3
    /// CID, hashed from the copy the store keeps. A block already stored keeps its bytes and
    /// version.
    ///
    /// # Errors
    ///
    /// - [`Error::ForeignScope`] if `scope` is another store's.
    /// - [`Error::ScopeNotOpen`] if `scope` is not open.
    /// - [`Error::Malformed`] if DRISL bytes do not decode.
    pub fn put(&self, scope: ScopeId, codec: Codec, bytes: &[u8]) -> Result<Cid<Bdasl>, Error> {
        self.own(scope)?;
        let bytes = Bytes::copy_from_slice(bytes);
        let cid = Cid::<Bdasl>::of(codec, HashFn::Blake3, &bytes);
        let links = links(codec, &bytes).map_err(|source| Error::Malformed { cid, source })?;
        let mut state = self.state();
        let State {
            blocks,
            scopes,
            last_version,
            ..
        } = &mut *state;
        let claims = &mut scopes
            .get_mut(&scope)
            .ok_or(Error::ScopeNotOpen(scope))?
            .claims;
        blocks.entry(cid).or_insert_with(|| {
            *last_version += 1;
            Block {
                bytes,
                links,
                version: Version(*last_version),
            }
        });
        claims.insert(cid);
        Ok(cid)
    }

    /// Claim the stored block `cid` for `scope`.
    ///
    /// # Errors
    ///
    /// - [`Error::ForeignScope`] if `scope` is another store's.
    /// - [`Error::ScopeNotOpen`] if `scope` is not open.
    /// - [`Error::Missing`] if `cid` is not stored.
    pub fn claim(&self, scope: ScopeId, cid: Cid<Bdasl>) -> Result<(), Error> {
        self.own(scope)?;
        let mut state = self.state();
        let State { blocks, scopes, .. } = &mut *state;
        let claims = &mut scopes
            .get_mut(&scope)
            .ok_or(Error::ScopeNotOpen(scope))?
            .claims;
        if !blocks.contains_key(&cid) {
            return Err(Error::Missing(cid));
        }
        claims.insert(cid);
        Ok(())
    }

    /// Drop `scope`'s claim on `cid`. Other scopes' claims on it stay.
    ///
    /// # Errors
    ///
    /// - [`Error::ForeignScope`] if `scope` is another store's.
    /// - [`Error::ScopeNotOpen`] if `scope` is not open.
    /// - [`Error::NotClaimed`] if `scope` holds no claim on `cid`.
    pub fn release(&self, scope: ScopeId, cid: Cid<Bdasl>) -> Result<(), Error> {
        self.own(scope)?;
        if self.state().scope(scope)?.claims.remove(&cid) {
            Ok(())
        } else {
            Err(Error::NotClaimed { scope, cid })
        }
    }

    /// Close `scope` and its open descendants, dropping all their claims, and return the scopes
    /// closed in closing order: each child before its parent, `scope` last.
    ///
    /// # Errors
    ///
    /// - [`Error::ForeignScope`] if `scope` is another store's.
    /// - [`Error::ScopeNotOpen`] if `scope` is not open.
    pub fn close(&self, scope: ScopeId) -> Result<Vec<ScopeId>, Error> {
        self.own(scope)?;
        let mut state = self.state();
        let parent = state.scope(scope)?.parent;
        // A pre-order walk, reversed, puts every child before its parent.
        let mut closed = Vec::new();
        let mut stack = vec![scope];
        while let Some(id) = stack.pop() {
            closed.push(id);
            if let Some(open) = state.scopes.get(&id) {
                stack.extend(&open.children);
            }
        }
        closed.reverse();
        for id in &closed {
            state.scopes.remove(id);
        }
        if let Some(parent) = parent.and_then(|parent| state.scopes.get_mut(&parent)) {
            parent.children.remove(&scope);
        }
        Ok(closed)
    }

    /// The block `cid`, re-checked against its CID, or `None` if it is not stored.
    ///
    /// # Errors
    ///
    /// [`Error::Corrupt`] if the stored bytes do not hash to `cid`.
    pub fn get(&self, cid: Cid<Bdasl>) -> Result<Option<Fact<Cid<Bdasl>>>, Error> {
        let Some(bytes) = self
            .state()
            .blocks
            .get(&cid)
            .map(|block| block.bytes.clone())
        else {
            return Ok(None);
        };
        Fact::new(cid, bytes)
            .map(Some)
            .map_err(|source| Error::Corrupt { cid, source })
    }

    /// The version of the stored block `cid`, or `None` if it is not stored.
    pub fn version(&self, cid: Cid<Bdasl>) -> Option<Version> {
        self.state().blocks.get(&cid).map(|block| block.version)
    }

    /// Pin `root` under `name`, and return the root `name` pinned before, which it no longer
    /// retains.
    ///
    /// # Errors
    ///
    /// [`Error::Incomplete`] unless `root` and its whole link closure are stored.
    pub fn pin(&self, name: &str, root: Cid<Bdasl>) -> Result<Option<Cid<Bdasl>>, Error> {
        let mut state = self.state();
        let (_, missing) = state.closure([root]);
        if !missing.is_empty() {
            return Err(Error::Incomplete { root, missing });
        }
        Ok(state.pins.insert(name.to_owned(), root))
    }

    /// Remove the pin `name` and return its root.
    ///
    /// # Errors
    ///
    /// [`Error::NotPinned`] if no pin has this name.
    pub fn unpin(&self, name: &str) -> Result<Cid<Bdasl>, Error> {
        self.state()
            .pins
            .remove(name)
            .ok_or_else(|| Error::NotPinned(name.to_owned()))
    }

    /// The root pinned under `name`.
    pub fn resolve(&self, name: &str) -> Option<Cid<Bdasl>> {
        self.state().pins.get(name).copied()
    }

    /// Mark without sweeping: a dry run of [`MemoryStore::collect`].
    pub fn plan(&self) -> CollectPlan {
        self.state().plan(self.id)
    }

    /// Sweep `plan`, perhaps made long before by this store: remove each condemned block that still
    /// has the version the plan saw and is unmarked now. Removes nothing on
    /// [`Backend::RetentionOnly`].
    ///
    /// # Errors
    ///
    /// [`Error::ForeignPlan`] if another store made `plan`; its versions say nothing about this
    /// store's blocks.
    pub fn sweep(&self, plan: &CollectPlan) -> Result<CollectReport, Error> {
        if plan.store != self.id {
            return Err(Error::ForeignPlan);
        }
        let mut state = self.state();
        let live_by_reason = state.live_by_reason();
        Ok(state.sweep(self.backend, &plan.condemned, live_by_reason))
    }

    /// Mark and sweep at once. Removes nothing on [`Backend::RetentionOnly`].
    pub fn collect(&self) -> CollectReport {
        let mut state = self.state();
        let CollectPlan {
            live_by_reason,
            condemned,
            ..
        } = state.plan(self.id);
        state.sweep(self.backend, &condemned, live_by_reason)
    }

    /// Refuse a scope another store opened.
    fn own(&self, scope: ScopeId) -> Result<(), Error> {
        if scope.store == self.id {
            Ok(())
        } else {
            Err(Error::ForeignScope(scope))
        }
    }

    fn state(&self) -> MutexGuard<'_, State> {
        // No method panics while it holds the lock.
        self.state.lock().expect("the store lock is not poisoned")
    }
}

impl State {
    fn scope(&mut self, id: ScopeId) -> Result<&mut Scope, Error> {
        self.scopes.get_mut(&id).ok_or(Error::ScopeNotOpen(id))
    }

    /// The stored blocks that `roots` reach by links, and the CIDs they reach that are not stored.
    fn closure(
        &self,
        roots: impl IntoIterator<Item = Cid<Bdasl>>,
    ) -> (BTreeSet<Cid<Bdasl>>, BTreeSet<Cid<Bdasl>>) {
        let (mut stored, mut missing) = (BTreeSet::new(), BTreeSet::new());
        let mut stack: Vec<_> = roots.into_iter().collect();
        while let Some(cid) = stack.pop() {
            if stored.contains(&cid) || missing.contains(&cid) {
                continue;
            }
            match self.blocks.get(&cid) {
                Some(block) => {
                    stored.insert(cid);
                    stack.extend(&block.links);
                }
                None => {
                    missing.insert(cid);
                }
            }
        }
        (stored, missing)
    }

    fn live_by_reason(&self) -> LiveByReason {
        let pins = self
            .pins
            .iter()
            .map(|(name, root)| (Reason::Pin(name.clone()), self.closure([*root]).0));
        let claims = self
            .scopes
            .iter()
            .filter(|(_, scope)| !scope.claims.is_empty())
            .map(|(id, scope)| {
                let (stored, _) = self.closure(scope.claims.iter().copied());
                (Reason::Claim(*id), stored)
            });
        pins.chain(claims).collect()
    }

    fn plan(&self, store: StoreId) -> CollectPlan {
        let live_by_reason = self.live_by_reason();
        let live: BTreeSet<_> = live_by_reason.values().flatten().collect();
        let condemned = self
            .blocks
            .iter()
            .filter(|(cid, _)| !live.contains(cid))
            .map(|(cid, block)| (*cid, block.version))
            .collect();
        CollectPlan {
            store,
            live_by_reason,
            condemned,
        }
    }

    fn sweep(
        &mut self,
        backend: Backend,
        condemned: &BTreeMap<Cid<Bdasl>, Version>,
        live_by_reason: LiveByReason,
    ) -> CollectReport {
        let mut reclaimed = BTreeSet::new();
        if backend == Backend::Collecting {
            let live: BTreeSet<_> = live_by_reason.values().flatten().collect();
            for (cid, version) in condemned {
                let current = self.blocks.get(cid).map(|block| block.version);
                if current == Some(*version) && !live.contains(cid) {
                    self.blocks.remove(cid);
                    reclaimed.insert(*cid);
                }
            }
        }
        CollectReport {
            reclaimed,
            retained: self.blocks.keys().copied().collect(),
            live_by_reason,
        }
    }
}

/// Why a store operation failed.
#[derive(Debug)]
pub enum Error {
    /// The scope is closed or was never opened.
    ScopeNotOpen(ScopeId),
    /// Another store opened the scope.
    ForeignScope(ScopeId),
    /// Another store made the collection plan.
    ForeignPlan,
    /// The block is not stored.
    Missing(Cid<Bdasl>),
    /// The scope holds no claim on the block.
    NotClaimed {
        /// The scope.
        scope: ScopeId,
        /// The block.
        cid: Cid<Bdasl>,
    },
    /// Bytes put as DRISL do not decode, so their links are unknown.
    Malformed {
        /// The CID the bytes would have.
        cid: Cid<Bdasl>,
        /// The decode error.
        source: covalence_lib_dasl::Error,
    },
    /// Part of a root's link closure is not stored.
    Incomplete {
        /// The root.
        root: Cid<Bdasl>,
        /// The linked CIDs, perhaps the root itself, that are not stored.
        missing: BTreeSet<Cid<Bdasl>>,
    },
    /// No pin has this name.
    NotPinned(String),
    /// The stored bytes do not hash to their CID.
    Corrupt {
        /// The block.
        cid: Cid<Bdasl>,
        /// The check that failed.
        source: covalence_lib_cid::Error,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::ScopeNotOpen(scope) => write!(f, "{scope:?} is not open"),
            Error::ForeignScope(scope) => write!(f, "{scope:?} belongs to another store"),
            Error::ForeignPlan => write!(f, "the collection plan belongs to another store"),
            Error::Missing(cid) => write!(f, "{cid} is not stored"),
            Error::NotClaimed { scope, cid } => write!(f, "{scope:?} holds no claim on {cid}"),
            Error::Malformed { cid, .. } => write!(f, "the bytes of {cid} are not DRISL"),
            Error::Incomplete { root, missing } => write!(
                f,
                "{} blocks in the closure of {root} are not stored",
                missing.len()
            ),
            Error::NotPinned(name) => write!(f, "no pin is named {name:?}"),
            Error::Corrupt { cid, .. } => {
                write!(f, "the bytes stored under {cid} do not hash to it")
            }
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Malformed { source, .. } => Some(source),
            Error::Corrupt { source, .. } => Some(source),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn get_rechecks_the_stored_bytes() -> Result<(), Error> {
        let store = MemoryStore::new(Backend::Collecting);
        let scope = store.open_scope(None)?;
        let cid = store.put(scope, Codec::Raw, b"leaf")?;
        assert_eq!(store.get(cid)?.expect("stored").bytes(), &b"leaf"[..]);
        // A storage fault: the bytes under the CID change.
        store.state().blocks.get_mut(&cid).expect("stored").bytes = Bytes::from_static(b"jeaf");
        assert!(matches!(store.get(cid), Err(Error::Corrupt { cid: bad, .. }) if bad == cid));
        Ok(())
    }
}

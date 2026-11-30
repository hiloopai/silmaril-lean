//! The end-to-end storage fixture of shared-cas-spec §3, over any blocks: two checker jobs claim
//! the same imported arena, one also writes temporary nodes, the other's accepted result is pinned,
//! and after both scopes close only the temporary nodes are unreachable.

use std::{collections::BTreeSet, panic, thread};

use covalence_lib_cid::{Bdasl, Cid, Codec};

use crate::{
    Backend, Capabilities, CollectReport, Error, LiveByReason, MemoryStore, Reason, ScopeId, links,
};

/// The name the fixture pins the accepted result under.
pub const PUBLISHED: &str = "published";

/// A block to write: its codec and bytes.
pub type Block = (Codec, Vec<u8>);

/// The blocks of [`two_checkers_share_an_import`]. Each list is non-empty and in writing order.
#[derive(Clone, Debug)]
pub struct SharedImport {
    /// The imported arena and its closure. Both jobs claim the last block, the import root.
    pub import: Vec<Block>,
    /// Job A's temporary nodes. None may be in the published closure.
    pub temporaries: Vec<Block>,
    /// Job B's accepted result. The last block is the published root, which must reach every
    /// import and result block.
    pub result: Vec<Block>,
}

/// What [`two_checkers_share_an_import`] observed.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// The store's capabilities.
    pub capabilities: Capabilities,
    /// Job A's scope, which wrote the temporary nodes.
    pub job_a: ScopeId,
    /// Job B's scope, which wrote the result.
    pub job_b: ScopeId,
    /// The block both jobs claimed.
    pub import_root: Cid<Bdasl>,
    /// Job A's temporary nodes.
    pub temporaries: BTreeSet<Cid<Bdasl>>,
    /// The pinned result.
    pub published: Cid<Bdasl>,
    /// The published root's closure, read back and re-checked after the last collection.
    pub published_closure: BTreeSet<Cid<Bdasl>>,
    /// Collection with both job scopes open and the importer's closed.
    pub while_open: CollectReport,
    /// The blocks the dry run found unmarked once both job scopes closed.
    pub unmarked: BTreeSet<Cid<Bdasl>>,
    /// Collection once both job scopes closed.
    pub after_close: CollectReport,
}

/// Run the fixture on a new `backend` store, checking each step:
///
/// 1. An importer scope writes `import`. Two checker jobs, on two threads, each open a scope and
///    claim the import root; job A writes `temporaries`, job B writes `result`. The importer
///    closes.
/// 2. Collection reclaims nothing; only the two job scopes mark blocks, and each marks the whole
///    import closure.
/// 3. The result is pinned as [`PUBLISHED`], and both job scopes close.
/// 4. The dry run finds exactly the temporary nodes unmarked, on either backend.
/// 5. Collection reclaims exactly the temporary nodes if the store reclaims, and nothing
///    otherwise. Only the pin marks blocks, and it marks the published closure.
/// 6. The published closure still resolves, every block re-checked.
///
/// # Errors
///
/// A store operation's error.
///
/// # Panics
///
/// If the blocks do not have the shape [`SharedImport`] describes, or the store fails a step.
pub fn two_checkers_share_an_import(
    backend: Backend,
    blocks: &SharedImport,
) -> Result<Outcome, Error> {
    assert!(
        [&blocks.import, &blocks.temporaries, &blocks.result]
            .iter()
            .all(|list| !list.is_empty()),
        "fixture input: every block list is non-empty"
    );
    let store = &MemoryStore::new(backend);
    let importer = store.open_scope(None)?;
    let import = put_all(store, importer, &blocks.import)?;
    let import_root = import[import.len() - 1];
    let job = |blocks: &[Block]| {
        let scope = store.open_scope(None)?;
        store.claim(scope, import_root)?;
        Ok::<_, Error>((scope, put_all(store, scope, blocks)?))
    };
    let (a, b) = thread::scope(|threads| {
        let a = threads.spawn(|| job(&blocks.temporaries));
        let b = threads.spawn(|| job(&blocks.result));
        (join(a), join(b))
    });
    let ((job_a, temporaries), (job_b, result)) = (a?, b?);
    let temporaries: BTreeSet<_> = temporaries.into_iter().collect();
    let published = result[result.len() - 1];
    store.close(importer)?;

    let import_closure = resolve_closure(store, import_root)?;
    let published_closure = resolve_closure(store, published)?;
    assert!(
        import
            .iter()
            .chain(&result)
            .all(|cid| published_closure.contains(cid)),
        "fixture input: the published root must reach every import and result block"
    );
    assert!(
        temporaries.is_disjoint(&published_closure),
        "fixture input: no temporary node may be published"
    );

    let while_open = store.collect();
    assert!(
        while_open.reclaimed.is_empty(),
        "collection removed blocks that open scopes claim"
    );
    assert_eq!(
        while_open
            .live_by_reason
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([Reason::Claim(job_a), Reason::Claim(job_b)]),
        "only the two job scopes mark blocks once the importer closes"
    );
    assert!(
        while_open
            .live_by_reason
            .values()
            .all(|live| live.is_superset(&import_closure)),
        "each job's claim marks the whole import closure"
    );

    store.pin(PUBLISHED, published)?;
    store.close(job_a)?;
    store.close(job_b)?;

    let unmarked: BTreeSet<_> = store.plan().condemned().keys().copied().collect();
    assert_eq!(
        unmarked, temporaries,
        "exactly the temporary nodes are unmarked"
    );

    let after_close = store.collect();
    let capabilities = store.capabilities();
    let (reclaimed, retained) = if capabilities.reclaims {
        (temporaries.clone(), published_closure.clone())
    } else {
        (BTreeSet::new(), &published_closure | &temporaries)
    };
    assert_eq!(after_close.reclaimed, reclaimed, "reclaimed blocks");
    assert_eq!(after_close.retained, retained, "retained blocks");
    assert_eq!(
        after_close.live_by_reason,
        LiveByReason::from([(Reason::Pin(PUBLISHED.into()), published_closure.clone())]),
        "only the pin marks blocks, and it marks the published closure"
    );
    let root = store.resolve(PUBLISHED).expect("the result is pinned");
    assert_eq!(
        resolve_closure(store, root)?,
        published_closure,
        "the published closure resolves after collection"
    );

    Ok(Outcome {
        capabilities,
        job_a,
        job_b,
        import_root,
        temporaries,
        published,
        published_closure,
        while_open,
        unmarked,
        after_close,
    })
}

/// The link closure of `root`, read through [`MemoryStore::get`], which re-checks each block, with
/// links decoded from the checked bytes.
///
/// # Errors
///
/// [`Error::Missing`] for a block that is not stored, or the read's or decode's error.
pub fn resolve_closure(
    store: &MemoryStore,
    root: Cid<Bdasl>,
) -> Result<BTreeSet<Cid<Bdasl>>, Error> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(cid) = stack.pop() {
        if !seen.insert(cid) {
            continue;
        }
        let fact = store.get(cid)?.ok_or(Error::Missing(cid))?;
        let codec = Codec::from_code(cid.codec()).expect("a BDASL CID has a DASL codec");
        stack
            .extend(links(codec, fact.bytes()).map_err(|source| Error::Malformed { cid, source })?);
    }
    Ok(seen)
}

/// Write `blocks` through `scope`, returning their CIDs in order.
fn put_all(
    store: &MemoryStore,
    scope: ScopeId,
    blocks: &[Block],
) -> Result<Vec<Cid<Bdasl>>, Error> {
    blocks
        .iter()
        .map(|(codec, bytes)| store.put(scope, *codec, bytes))
        .collect()
}

fn join<T>(thread: thread::ScopedJoinHandle<'_, T>) -> T {
    thread
        .join()
        .unwrap_or_else(|payload| panic::resume_unwind(payload))
}

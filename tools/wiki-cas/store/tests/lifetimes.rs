//! Storage-arena lifetimes through the public API.

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_cid::{Bdasl, Cid, Codec, HashFn};
use covalence_lib_dasl::Value;
use wiki_store::{
    Backend, Error, MemoryStore, Reason,
    fixture::{self, SharedImport},
};

fn cid(codec: Codec, bytes: &[u8]) -> Cid<Bdasl> {
    Cid::<Bdasl>::of(codec, HashFn::Blake3, bytes)
}

/// A DRISL record of type `kind` with the given links.
fn record(kind: &str, links: &[(&str, Cid<Bdasl>)]) -> Vec<u8> {
    let mut map = BTreeMap::from([("$type".to_owned(), Value::String(kind.to_owned()))]);
    map.extend(
        links
            .iter()
            .map(|(key, cid)| ((*key).to_owned(), Value::Link(*cid))),
    );
    Value::Map(map).encode().expect("a small record encodes")
}

fn set<const N: usize>(cids: [Cid<Bdasl>; N]) -> BTreeSet<Cid<Bdasl>> {
    BTreeSet::from(cids)
}

#[test]
fn two_checkers_share_an_import() -> Result<(), Error> {
    let leaf = b"imported leaf".to_vec();
    let arena = record("test.importedArena", &[("leaf", cid(Codec::Raw, &leaf))]);
    let scratch = b"job A scratch".to_vec();
    let temporary = record(
        "test.temporaryNode",
        &[
            ("arena", cid(Codec::Drisl, &arena)),
            ("scratch", cid(Codec::Raw, &scratch)),
        ],
    );
    let result = record(
        "test.acceptedCheck",
        &[("arena", cid(Codec::Drisl, &arena))],
    );
    let published_closure = set([
        cid(Codec::Drisl, &result),
        cid(Codec::Drisl, &arena),
        cid(Codec::Raw, &leaf),
    ]);
    let temporaries = set([cid(Codec::Raw, &scratch), cid(Codec::Drisl, &temporary)]);
    let blocks = SharedImport {
        import: vec![(Codec::Raw, leaf), (Codec::Drisl, arena)],
        temporaries: vec![(Codec::Raw, scratch), (Codec::Drisl, temporary)],
        result: vec![(Codec::Drisl, result)],
    };

    let collecting = fixture::two_checkers_share_an_import(Backend::Collecting, &blocks)?;
    assert!(collecting.capabilities.reclaims);
    assert_eq!(collecting.published_closure, published_closure);
    assert_eq!(collecting.after_close.reclaimed, temporaries);

    let retaining = fixture::two_checkers_share_an_import(Backend::RetentionOnly, &blocks)?;
    assert!(!retaining.capabilities.reclaims);
    assert!(retaining.after_close.reclaimed.is_empty());
    assert_eq!(
        retaining.after_close.retained,
        &published_closure | &temporaries
    );
    // The same logical outcome: the same blocks unmarked, the same marks after close.
    assert_eq!(retaining.unmarked, collecting.unmarked);
    assert_eq!(
        retaining.after_close.live_by_reason,
        collecting.after_close.live_by_reason
    );
    Ok(())
}

#[test]
fn a_claim_released_by_one_scope_is_kept_by_another() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let (first, second) = (store.open_scope(None)?, store.open_scope(None)?);
    let shared = store.put(first, Codec::Raw, b"shared")?;
    store.claim(second, shared)?;
    store.release(first, shared)?;
    assert!(matches!(
        store.release(first, shared),
        Err(Error::NotClaimed { .. })
    ));

    let report = store.collect();
    assert!(report.reclaimed.is_empty());
    assert_eq!(
        report.live_by_reason,
        BTreeMap::from([(Reason::Claim(second), set([shared]))])
    );

    store.release(second, shared)?;
    assert_eq!(store.collect().reclaimed, set([shared]));
    assert!(store.get(shared)?.is_none());
    assert!(matches!(
        store.claim(second, shared),
        Err(Error::Missing(_))
    ));
    Ok(())
}

#[test]
fn closing_the_last_claimant_without_a_pin_makes_the_block_reclaimable() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let (writer, reader) = (store.open_scope(None)?, store.open_scope(None)?);
    let leaf = store.put(writer, Codec::Raw, b"leaf")?;
    let node = store.put(
        writer,
        Codec::Drisl,
        &record("test.node", &[("leaf", leaf)]),
    )?;
    // The second scope claims only the node; the link retains the leaf.
    store.claim(reader, node)?;

    store.close(writer)?;
    assert!(store.collect().reclaimed.is_empty());

    store.close(reader)?;
    assert_eq!(store.collect().reclaimed, set([node, leaf]));
    Ok(())
}

#[test]
fn pin_of_a_root_with_a_missing_child_is_reported() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let scope = store.open_scope(None)?;
    let child = cid(Codec::Raw, b"late child");
    let root = store.put(
        scope,
        Codec::Drisl,
        &record("test.root", &[("child", child)]),
    )?;

    match store.pin("published", root) {
        Err(Error::Incomplete {
            root: reported,
            missing,
        }) => {
            assert_eq!((reported, missing), (root, set([child])));
        }
        other => panic!("pinned an incomplete closure: {other:?}"),
    }
    assert_eq!(store.resolve("published"), None);

    store.put(scope, Codec::Raw, b"late child")?;
    assert_eq!(store.pin("published", root)?, None);
    store.close(scope)?;
    assert!(store.collect().reclaimed.is_empty());
    Ok(())
}

#[test]
fn closing_a_scope_closes_its_open_children_first() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let job = store.open_scope(None)?;
    let (left, right) = (store.open_scope(Some(job))?, store.open_scope(Some(job))?);
    let deep = store.open_scope(Some(right))?;
    let temporary = store.put(deep, Codec::Raw, b"temporary")?;

    // Closing a child leaves its parent and siblings open.
    assert_eq!(store.close(left)?, [left]);
    let kept = store.put(job, Codec::Raw, b"kept by the job")?;
    assert!(store.collect().reclaimed.is_empty());

    assert_eq!(store.close(job)?, [deep, right, job]);
    for scope in [job, left, right, deep] {
        assert!(
            matches!(store.put(scope, Codec::Raw, b"late"), Err(Error::ScopeNotOpen(s)) if s == scope)
        );
    }
    assert!(matches!(
        store.open_scope(Some(job)),
        Err(Error::ScopeNotOpen(_))
    ));
    assert_eq!(store.collect().reclaimed, set([temporary, kept]));
    Ok(())
}

#[test]
fn reads_do_not_claim() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let scope = store.open_scope(None)?;
    let block = store.put(scope, Codec::Raw, b"read me")?;
    store.close(scope)?;

    assert_eq!(store.get(block)?.expect("stored").bytes(), &b"read me"[..]);
    assert_eq!(store.collect().reclaimed, set([block]));
    assert!(store.get(block)?.is_none());
    Ok(())
}

#[test]
fn unpinning_one_name_keeps_another_names_root() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let scope = store.open_scope(None)?;
    let first = store.put(scope, Codec::Raw, b"first root")?;
    let second = store.put(scope, Codec::Raw, b"second root")?;
    store.pin("a", first)?;
    store.pin("b", first)?;
    // Moving a name releases its old root only for that name.
    assert_eq!(store.pin("a", second)?, Some(first));
    store.close(scope)?;
    assert!(store.collect().reclaimed.is_empty());

    assert_eq!(store.unpin("b")?, first);
    assert_eq!(store.collect().reclaimed, set([first]));
    assert!(matches!(store.unpin("b"), Err(Error::NotPinned(_))));
    assert_eq!(store.resolve("a"), Some(second));
    Ok(())
}

#[test]
fn a_delayed_delete_cannot_remove_a_resurrected_block() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let first = store.open_scope(None)?;
    let block = store.put(first, Codec::Raw, b"resurrected")?;
    let old = store.version(block).expect("stored");
    // Writing a stored block claims it without rewriting it.
    let second = store.open_scope(None)?;
    store.put(second, Codec::Raw, b"resurrected")?;
    assert_eq!(store.version(block), Some(old));
    store.close(first)?;
    store.close(second)?;

    let delayed = store.plan();
    assert_eq!(delayed.condemned(), &BTreeMap::from([(block, old)]));
    assert_eq!(store.collect().reclaimed, set([block]));

    let third = store.open_scope(None)?;
    store.put(third, Codec::Raw, b"resurrected")?;
    let new = store.version(block).expect("stored again");
    assert_ne!(new, old);
    assert!(store.sweep(&delayed)?.reclaimed.is_empty());
    // Unmarked now, the new incarnation is still not the one the delete was planned for.
    store.close(third)?;
    assert!(store.sweep(&delayed)?.reclaimed.is_empty());
    assert!(store.get(block)?.is_some());
    assert_eq!(store.collect().reclaimed, set([block]));
    Ok(())
}

#[test]
fn a_sweep_spares_a_block_claimed_after_its_mark() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let writer = store.open_scope(None)?;
    let block = store.put(writer, Codec::Raw, b"claimed late")?;
    store.close(writer)?;
    let plan = store.plan();
    assert_eq!(plan.condemned().keys().collect::<Vec<_>>(), [&block]);

    let late = store.open_scope(None)?;
    store.claim(late, block)?;
    let report = store.sweep(&plan)?;
    assert!(report.reclaimed.is_empty());
    assert_eq!(report.retained, set([block]));
    Ok(())
}

#[test]
fn put_rejects_drisl_that_does_not_decode() -> Result<(), Error> {
    let store = MemoryStore::new(Backend::Collecting);
    let scope = store.open_scope(None)?;
    let truncated = &record("test.node", &[("leaf", cid(Codec::Raw, b"leaf"))])[..20];
    assert!(matches!(
        store.put(scope, Codec::Drisl, truncated),
        Err(Error::Malformed { .. })
    ));
    assert!(store.get(cid(Codec::Drisl, truncated))?.is_none());
    // The same bytes are a valid raw leaf.
    let raw = store.put(scope, Codec::Raw, truncated)?;
    assert_eq!(store.collect().retained, set([raw]));
    Ok(())
}

#[test]
fn a_scope_of_another_store_is_refused() -> Result<(), Error> {
    let (a, b) = (
        MemoryStore::new(Backend::Collecting),
        MemoryStore::new(Backend::Collecting),
    );
    // Each store numbers its scopes from the same start, so A's first scope and B's job share a
    // number.
    let foreign = a.open_scope(None)?;
    let job = b.open_scope(None)?;
    assert_eq!(format!("{foreign:?}"), format!("{job:?}"));
    assert_ne!(foreign, job);
    let held = b.put(job, Codec::Raw, b"held by B's job")?;
    let before = b.plan();

    let refused = |result: Result<(), Error>| {
        assert!(
            matches!(result, Err(Error::ForeignScope(scope)) if scope == foreign),
            "{result:?}"
        );
    };
    refused(b.release(foreign, held));
    refused(b.close(foreign).map(drop));
    refused(b.claim(foreign, held));
    refused(b.put(foreign, Codec::Raw, b"foreign write").map(drop));
    refused(b.open_scope(Some(foreign)).map(drop));

    // B is unchanged: the same marks and blocks, its job still open and holding its claim.
    assert_eq!(b.plan(), before);
    assert!(b.get(cid(Codec::Raw, b"foreign write"))?.is_none());
    assert!(b.collect().reclaimed.is_empty());
    b.release(job, held)?;
    assert_eq!(b.close(job)?, [job]);
    // A's scope is still open in A.
    a.put(foreign, Codec::Raw, b"A's own write")?;
    Ok(())
}

#[test]
fn a_plan_of_another_store_is_refused() -> Result<(), Error> {
    let (a, b) = (
        MemoryStore::new(Backend::Collecting),
        MemoryStore::new(Backend::Collecting),
    );
    // The same block, unmarked in both stores, at the same per-store version.
    for store in [&a, &b] {
        let scope = store.open_scope(None)?;
        store.put(scope, Codec::Raw, b"unmarked in both")?;
        store.close(scope)?;
    }
    let block = cid(Codec::Raw, b"unmarked in both");
    assert_eq!(a.version(block), b.version(block));
    let foreign = a.plan();
    assert_eq!(foreign.condemned(), b.plan().condemned());

    assert!(matches!(b.sweep(&foreign), Err(Error::ForeignPlan)));
    assert!(b.get(block)?.is_some());
    assert_eq!(b.version(block), a.version(block));
    // Each store's own plan still sweeps it.
    assert_eq!(a.sweep(&foreign)?.reclaimed, set([block]));
    assert_eq!(b.sweep(&b.plan())?.reclaimed, set([block]));
    Ok(())
}

#[test]
fn a_dropped_stores_handles_do_not_bind_its_successor() -> Result<(), Error> {
    let (scope, plan) = {
        let old = MemoryStore::new(Backend::Collecting);
        let scope = old.open_scope(None)?;
        old.put(scope, Codec::Raw, b"reclaimable")?;
        old.close(scope)?;
        (scope, old.plan())
    };
    // A fresh store in the same process, perhaps at the same address, that reuses the numbers.
    let new = MemoryStore::new(Backend::Collecting);
    let job = new.open_scope(None)?;
    let block = new.put(job, Codec::Raw, b"reclaimable")?;
    new.release(job, block)?;
    assert!(matches!(new.close(scope), Err(Error::ForeignScope(s)) if s == scope));
    assert!(matches!(new.sweep(&plan), Err(Error::ForeignPlan)));
    assert!(new.get(block)?.is_some());
    // The job is still open: closing it is the first close.
    assert_eq!(new.close(job)?, [job]);
    Ok(())
}

//! The store facade, theory closure and the closure walker.

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_cid::Format;
use covalence_lib_dasl::Value;

use super::fixture::{Wiki, term};
use crate::*;

#[test]
fn reads_are_checked_and_classified() {
    let w = Wiki::new();
    assert_eq!(w.store.get::<ClaimV1>(&w.c3).unwrap().theory, w.order);
    let blob = w.store.put_raw(&b"blob"[..]).unwrap();
    assert_eq!(&w.store.get_raw(&blob).unwrap()[..], b"blob");
    let missing = record_link(b"never stored");
    assert_eq!(
        w.store.get::<ClaimV1>(&missing).unwrap_err().fault(),
        Fault::Missing
    );
    w.store.cas().replace(&w.w3b, b"other bytes");
    let error = w.store.get::<WitnessV1>(&w.w3b).unwrap_err();
    assert!(matches!(error, GetError::Corrupt { .. }), "{error}");
    let error = w.store.get::<WitnessV1>(&w.c3).unwrap_err();
    assert!(
        matches!(&error, GetError::WrongType { actual: BlockKind::Record(ty), .. } if *ty == ClaimV1::TYPE)
    );
    assert_eq!(
        w.store.get::<ClaimV1>(&blob).unwrap_err().fault(),
        Fault::WrongType
    );
    assert_eq!(
        w.store.get_raw(&w.c3).unwrap_err().fault(),
        Fault::WrongType
    );
    // Raw bytes read through a DRISL link: hash-valid, not DRISL.
    let as_record = Link::new(Format::DRISL_BLAKE3, blob.digest()).unwrap();
    assert!(matches!(
        w.store.get::<ClaimV1>(&as_record),
        Err(GetError::Malformed { .. })
    ));
    // The right $type with a broken schema.
    let mut map = BTreeMap::new();
    map.insert("$type".to_owned(), Value::String(ClaimV1::TYPE.into()));
    let broken = w.store.put_value(&Value::Map(map)).unwrap();
    let error = w.store.get::<ClaimV1>(&broken).unwrap_err();
    assert!(matches!(error, GetError::Schema { .. }) && error.fault() == Fault::Malformed);
    // Arenas are checked against their role.
    assert!(matches!(
        w.store.get_arena(&w.s3, Expect::DeclArena),
        Err(GetError::WrongType { .. })
    ));
    assert!(w.store.get_arena(&w.s3, Expect::TermArena).is_ok());
}

#[test]
fn theories_are_closed_under_imports() {
    let w = Wiki::new();
    w.store
        .get::<TheoryV1>(&w.order)
        .unwrap()
        .closed(&w.store)
        .unwrap();
    let open = TheoryV1 {
        logic: w.logic,
        decls: BTreeSet::from([w.le, w.le_trans]),
    };
    assert!(
        matches!(open.closed(&w.store), Err(TheoryError::NotClosed { import, .. }) if import == w.alpha)
    );
    let gone = TheoryV1 {
        logic: w.logic,
        decls: BTreeSet::from([record_link(b"absent")]),
    };
    assert!(
        matches!(gone.closed(&w.store), Err(TheoryError::Resolve { source, .. }) if source.fault() == Fault::Missing)
    );
    let sentence = TheoryV1 {
        logic: w.logic,
        decls: BTreeSet::from([w.s3]),
    };
    assert!(
        matches!(sentence.closed(&w.store), Err(TheoryError::Resolve { source, .. }) if source.fault() == Fault::WrongType)
    );
}

fn snapshot(w: &Wiki) -> (Link, SnapshotV1) {
    let mut context = w.v2();
    for check in [w.k3a(), w.kr2(), w.k4()] {
        let admitted = admit(&w.policy, &w.evidence(w.judge(&check)), &context).unwrap();
        context.record(admitted).unwrap();
    }
    let snapshot = context.snapshot(w.receipt, w.policy_link, None).unwrap();
    (w.store.put(&snapshot).unwrap(), snapshot)
}

const BUDGET: Budget = Budget {
    max_blocks: 10_000,
    max_bytes: 1 << 24,
};

#[test]
fn walks_a_complete_closure() {
    let w = Wiki::new();
    let (link, _) = snapshot(&w);
    let walk = walk_snapshot(&w.store, link, BUDGET);
    assert!(walk.is_complete(), "{:?}", walk.problems);
    let closure = walk.links();
    for expected in [
        link,
        w.receipt,
        w.order,
        w.rel2,
        w.c3,
        w.c4,
        w.cr2,
        w.w3a,
        w.w4,
        w.wr2,
        w.d3,
        w.s3,
        w.alpha,
        w.r_symm2,
        w.issuer,
        w.policy_link,
        w.epoch.manifest(),
        w.epoch.checker().code,
        w.epoch.state().corpus,
        w.wbad,
        w.logic,
    ] {
        assert!(closure.contains(&expected), "{expected}");
    }
    assert!(!closure.contains(&w.r_symm1) && !closure.contains(&w.rel1));
    assert_eq!(
        walk.external.len(),
        2,
        "the source index and tree are named, not fetched"
    );
    assert_eq!(
        walk.bytes,
        closure
            .iter()
            .map(|link| w.store.read(link).unwrap().len() as u64)
            .sum::<u64>()
    );
    assert_eq!(walk.blocks[&w.d3], BlockKind::Arena { decl: true });
    assert_eq!(walk.blocks[&w.epoch.checker().code], BlockKind::Raw);
}

#[test]
fn reports_missing_corrupt_and_wrong_type_blocks() {
    let w = Wiki::new();
    let (link, snapshot) = snapshot(&w);
    w.store.cas().remove(&w.le_trans);
    w.store.cas().replace(&w.w3b, b"tampered");
    let mut misfiled = snapshot.clone();
    misfiled.policy = w.c3;
    misfiled.witnesses.insert(w.w3b);
    let misfiled_link = w.store.put(&misfiled).unwrap();
    let walk = walk_snapshot(&w.store, misfiled_link, BUDGET);
    let faults = |fault| {
        walk.problems
            .iter()
            .filter(|problem| problem.error.fault() == fault)
            .map(|problem| problem.error.link())
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(faults(Fault::Missing), BTreeSet::from([w.le_trans]));
    assert_eq!(faults(Fault::Corrupt), BTreeSet::from([w.w3b]));
    assert_eq!(faults(Fault::WrongType), BTreeSet::from([w.c3]));
    assert!(
        walk.blocks.contains_key(&w.alpha),
        "the rest of the closure is still walked"
    );
    // A claim whose sentence is a declaration arena.
    let wrong = w
        .store
        .put(&ClaimV1 {
            logic: w.logic,
            theory: w.order,
            sentence: w.d3,
        })
        .unwrap();
    let walk = crate::walk(
        &w.store,
        Edge {
            link: wrong,
            expect: Expect::Record(ClaimV1::TYPE),
        },
        BUDGET,
    );
    assert!(walk.problems.iter().any(|problem| matches!(
        problem.error,
        GetError::WrongType { link, expected: Expect::TermArena, .. } if link == w.d3
    )));
    // A malformed block.
    let blob = w.store.put_raw(&b"not drisl"[..]).unwrap();
    let as_record = Link::new(Format::DRISL_BLAKE3, blob.digest()).unwrap();
    let walk = crate::walk(
        &w.store,
        Edge {
            link: as_record,
            expect: Expect::TermArena,
        },
        BUDGET,
    );
    assert_eq!(walk.problems[0].error.fault(), Fault::Malformed);
    let _ = (link, term(&[], 0));
}

#[test]
fn budgets_leave_a_frontier() {
    let w = Wiki::new();
    let (link, _) = snapshot(&w);
    let walk = walk_snapshot(
        &w.store,
        link,
        Budget {
            max_blocks: 3,
            max_bytes: 1 << 24,
        },
    );
    assert_eq!(walk.blocks.len(), 3);
    assert!(!walk.frontier.is_empty() && !walk.is_complete());
    let full = walk_snapshot(&w.store, link, BUDGET);
    let walk = walk_snapshot(
        &w.store,
        link,
        Budget {
            max_blocks: 10_000,
            max_bytes: full.bytes - 1,
        },
    );
    assert!(walk.bytes < full.bytes && !walk.frontier.is_empty());
}

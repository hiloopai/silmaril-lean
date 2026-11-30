//! Lemma admission: every used theorem-kind dependency must be admitted in the same context,
//! whatever the theory lists and whatever the freshness flag says (review4 "Admission").

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_data::Bytes;

use super::fixture::{MockChecker, Wiki, epoch_of, names, term, with_decl};
use crate::*;

fn claim(w: &Wiki, theory: Link, sentence: Link) -> Link {
    w.store
        .put(&ClaimV1 {
            logic: w.logic,
            theory,
            sentence,
        })
        .unwrap()
}

fn witness(w: &Wiki, claim: Link, imports: &[Link], marker: i64) -> Link {
    w.store
        .put(&WitnessV1 {
            claim,
            proof: w.store.put_value(&term(imports, marker)).unwrap(),
        })
        .unwrap()
}

fn snapshot(w: &Wiki, context: &AdmissionContext) -> SnapshotV1 {
    context.snapshot(w.receipt, w.policy_link, None).unwrap()
}

/// Wiki.Order with the theorem le_trans3 listed as if it were a primitive.
fn order_with_lemma(w: &Wiki) -> TheoryV1 {
    TheoryV1 {
        logic: w.logic,
        decls: BTreeSet::from([w.alpha, w.le, w.le_trans, w.d3, {
            // le_refl, recovered from the order theory.
            let order = w.store.get::<TheoryV1>(&w.order).unwrap();
            *order
                .decls
                .iter()
                .find(|d| ![w.alpha, w.le, w.le_trans].contains(d))
                .unwrap()
        }]),
    }
}

/// Claim le_trans4 in the theory listing le_trans3, a witness using it, and the lemma claim.
fn listed_lemma_claims(w: &Wiki) -> (TheoryV1, Link, Link, Link) {
    let listed = order_with_lemma(w);
    let theory = w.store.put(&listed).unwrap();
    let c4 = claim(w, theory, w.store.get::<ClaimV1>(&w.c4).unwrap().sentence);
    let w4 = witness(w, c4, &[w.alpha, w.le, w.le_trans, w.d3], 30);
    let lemma = claim(w, theory, w.s3);
    (listed, c4, w4, lemma)
}

#[test]
fn run_check_assumes_lemmas_the_theory_lists() {
    let w = Wiki::new();
    let (_, _, w4, lemma) = listed_lemma_claims(&w);
    let checker = MockChecker {
        deps: BTreeMap::from([(w4, BTreeSet::from([w.alpha, w.le, w.le_trans, w.d3]))]),
        ..MockChecker::default()
    };
    let config = w.epoch.corpus().config.clone();
    let (_, check) = run_check(&w.store, &checker, &w.epoch, &w4, &config).unwrap();
    assert_eq!(check.assumptions, BTreeSet::from([lemma]));
}

#[test]
fn a_lemma_listed_in_the_theory_still_needs_its_claim() {
    let w = Wiki::new();
    let (listed, c4, w4, lemma) = listed_lemma_claims(&w);
    let deps = [w.alpha, w.le, w.le_trans, w.d3];
    // Assuming the lemma or not (the old seam did not), and fresh or not.
    let assumed = w.check(c4, w4, &deps, &[lemma]);
    let unassumed = w.check(c4, w4, &deps, &[]);
    let mut lax = w.policy.clone();
    lax.require_fresh_dependencies = false;
    let mut context = AdmissionContext::new(&w.epoch);
    // A context refuses a theory that lists a theorem, and is unchanged.
    let theory = w.store.put(&listed).unwrap();
    let empty = snapshot(&w, &context);
    assert!(matches!(
        context.add_theory(&w.store, &theory),
        Err(AddTheoryError::Theorem { decl, name }) if decl == w.d3 && name == names(&["Wiki", "Order", "le_trans3"])
    ));
    assert_eq!(snapshot(&w, &context), empty);
    // Admission does not rely on that: membership never satisfies a used lemma.
    context.add_theory_unchecked(listed);
    context.add_claim(c4);
    context.add_claim(lemma);
    let before = snapshot(&w, &context);
    for policy in [&w.policy, &lax] {
        for check in [&assumed, &unassumed] {
            let rejection = admit(policy, &w.evidence(w.judge(check)), &context).unwrap_err();
            assert!(
                matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims == &[lemma]),
                "{rejection:?}"
            );
        }
    }
    assert_eq!(snapshot(&w, &context), before);
    assert!(!context.is_admitted(&c4));
    // With the lemma admitted, the theory that lists it is still not a primitive theory.
    let lemma_witness = witness(&w, lemma, &[w.alpha, w.le, w.le_trans], 31);
    let lemma_check = w.check(lemma, lemma_witness, &[w.alpha, w.le, w.le_trans], &[]);
    context
        .record(admit(&w.policy, &w.evidence(w.judge(&lemma_check)), &context).unwrap())
        .unwrap();
    let before = snapshot(&w, &context);
    for policy in [&w.policy, &lax] {
        let rejection = admit(policy, &w.evidence(w.judge(&assumed)), &context).unwrap_err();
        assert!(
            matches!(&rejection, Rejection::NonPrimitiveTheory { theorems, .. } if theorems.len() == 1 && theorems[0].decl == w.d3),
            "{rejection:?}"
        );
    }
    assert_eq!(snapshot(&w, &context), before);
}

#[test]
fn freshness_off_does_not_waive_lemmas() {
    let w = Wiki::new();
    let mut lax = w.policy.clone();
    lax.require_fresh_dependencies = false;
    let context = w.v2();
    let before = snapshot(&w, &context);
    // le_trans4 used le_trans3 but its check does not assume the lemma's claim.
    let unassumed = w.check(w.c4, w.w4, &[w.alpha, w.le, w.le_trans, w.d3], &[]);
    let rejection = admit(&lax, &w.evidence(w.judge(&unassumed)), &context).unwrap_err();
    assert!(
        matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims == &[w.c3]),
        "{rejection:?}"
    );
    assert_eq!(snapshot(&w, &context), before);
}

#[test]
fn lemmas_of_lemmas_must_be_admitted() {
    let w = Wiki::new();
    let mut lax = w.policy.clone();
    lax.require_fresh_dependencies = false;
    // L1 = le_trans3 (d3), L2 = le_trans4 (d4, proved with L1), P proved with L2.
    let s4 = w.store.get::<ClaimV1>(&w.c4).unwrap().sentence;
    let d4 = w
        .store
        .put_value(&with_decl(
            &term(&[w.alpha, w.le], 13),
            "theorem",
            &["Wiki", "Order", "le_trans4"],
        ))
        .unwrap();
    assert_eq!(w.store.put_value(&term(&[w.alpha, w.le], 13)).unwrap(), s4);
    let c5 = claim(
        &w,
        w.order,
        w.store.put_value(&term(&[w.alpha, w.le], 40)).unwrap(),
    );
    let w5 = witness(&w, c5, &[w.alpha, w.le, w.le_trans, d4], 41);
    let p = w.check(c5, w5, &[w.alpha, w.le, w.le_trans, d4], &[w.c4]);
    let mut context = w.v2();
    context.add_claim(c5);
    let k4 = w.evidence(w.judge(&w.k4()));
    // L2 checked without assuming L1 (freshness off, so nothing else notices).
    let k4_unassumed =
        w.evidence(w.judge(&w.check(w.c4, w.w4, &[w.alpha, w.le, w.le_trans, w.d3], &[])));
    let p = w.evidence(w.judge(&p));
    for policy in [&w.policy, &lax] {
        let mut context = context.clone();
        let before = snapshot(&w, &context);
        // P before L2, and L2 before L1, are refused and change nothing.
        for (evidence, missing) in [(&p, w.c4), (&k4, w.c3)] {
            let rejection = admit(policy, evidence, &context).unwrap_err();
            assert!(
                matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims == &[missing]),
                "{rejection:?}"
            );
        }
        // L2 checked without assuming L1: stale when fresh, unsatisfied otherwise.
        let rejection = admit(policy, &k4_unassumed, &context).unwrap_err();
        assert!(
            matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims == &[w.c3])
                || policy.require_fresh_dependencies
                    && matches!(&rejection, Rejection::Stale { .. }),
            "{rejection:?}"
        );
        assert_eq!(snapshot(&w, &context), before);
        context
            .record(admit(policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap())
            .unwrap();
        assert!(matches!(
            admit(policy, &p, &context),
            Err(Rejection::UnsatisfiedAssumption { .. })
        ));
        // With L1 admitted, the L2 check that omits it is admitted only under the lax policy
        // through the honest check; P then needs L2 itself.
        context
            .record(admit(policy, &k4, &context).unwrap())
            .unwrap();
        context
            .record(admit(policy, &p, &context).unwrap())
            .unwrap();
        assert!(context.is_admitted(&c5));
    }
}

#[test]
fn an_epoch_for_another_logic_admits_nothing() {
    let w = Wiki::new();
    let other_logic = w
        .store
        .put(&LogicV1 {
            name: "another-logic".into(),
            profile: "another-logic-v1".into(),
            arena: ARENA_TYPE.into(),
            features: BTreeMap::new(),
        })
        .unwrap();
    let foreign = epoch_of(&w.store, b"wiki-checker v1", other_logic, 1, [w.w3a]);
    let mut policy = w.policy.clone();
    policy.checker = foreign.manifest();
    let mut check = w.k3a();
    check.checker = foreign.manifest();
    let mut context = AdmissionContext::new(&foreign);
    assert_eq!(context.logic(), other_logic);
    // Its context refuses theories under the claim's logic...
    assert!(matches!(
        context.add_theory(&w.store, &w.order),
        Err(AddTheoryError::Logic { expected, found }) if expected == other_logic && found == w.logic
    ));
    // ...and, theories aside, admission refuses the claim for its logic.
    context.add_theory_unchecked(w.store.get::<TheoryV1>(&w.order).unwrap());
    let rejection = admit(&policy, &w.evidence(w.judge(&check)), &context).unwrap_err();
    assert!(
        matches!(rejection, Rejection::EpochLogicMismatch { epoch, epoch_logic, logic } if epoch == foreign.manifest() && epoch_logic == other_logic && logic == w.logic),
        "{rejection:?}"
    );
    // A replayed snapshot under that epoch is refused the same way.
    let snapshot = SnapshotV1 {
        epoch: foreign.manifest(),
        policy: w.store.put(&policy).unwrap(),
        ..w.v2().snapshot(w.receipt, w.policy_link, None).unwrap()
    };
    let link = w.store.put(&snapshot).unwrap();
    assert!(matches!(
        replay(&w.store, &link, &policy),
        Err(ReplayError::Theory(AddTheoryError::Logic { .. }))
    ));
}

/// The records `judgment` binds, and its dependencies' blocks.
fn parts(
    w: &Wiki,
    judgment: Link,
) -> (
    JudgmentV1,
    IssuerV1,
    CheckV1,
    ClaimV1,
    WitnessV1,
    BTreeMap<Link, Bytes>,
) {
    let judgment = w.store.get::<JudgmentV1>(&judgment).unwrap();
    let issuer = w.store.get::<IssuerV1>(&judgment.issuer).unwrap();
    let check = w.store.get::<CheckV1>(&judgment.check).unwrap();
    let claim = w.store.get::<ClaimV1>(&check.claim).unwrap();
    let witness = w.store.get::<WitnessV1>(&check.witness).unwrap();
    let decls = check
        .dependencies
        .iter()
        .chain([&claim.sentence, &witness.proof])
        .map(|link| (*link, w.store.read(link).unwrap()))
        .collect();
    (judgment, issuer, check, claim, witness, decls)
}

#[test]
fn detached_decl_metadata_cannot_build_evidence() {
    let w = Wiki::new();
    let (judgment, issuer, check, claim, witness, decls) = parts(&w, w.judge(&w.k4()));
    let build = |decls: &BTreeMap<Link, Bytes>| {
        Evidence::new(
            judgment.clone(),
            issuer.clone(),
            check.clone(),
            claim.clone(),
            witness.clone(),
            decls,
        )
    };
    let evidence = build(&decls).unwrap();
    let d3 = &evidence.decls()[&w.d3];
    assert_eq!(
        (d3.kind, d3.name.clone(), d3.sentence),
        (
            DeclKind::Theorem,
            names(&["Wiki", "Order", "le_trans3"]),
            Some(w.s3)
        )
    );
    // le_trans3's key with the axiom le_trans's bytes (no lemma claim to satisfy).
    let mut as_axiom = decls.clone();
    as_axiom.insert(w.d3, decls[&w.le_trans].clone());
    assert!(matches!(
        build(&as_axiom),
        Err(EvidenceError::Binding { field: "check.dependencies", expected, actual }) if expected == w.d3 && actual == w.le_trans
    ));
    // The same statement under another name is another block, hence another key.
    let renamed = w
        .store
        .put_value(&with_decl(
            &term(&[w.alpha, w.le], 10),
            "theorem",
            &["Wiki", "Order", "renamed"],
        ))
        .unwrap();
    let mut wrong_name = decls.clone();
    wrong_name.insert(w.d3, w.store.read(&renamed).unwrap());
    assert!(matches!(
        build(&wrong_name),
        Err(EvidenceError::Binding { expected, actual, .. }) if expected == w.d3 && actual == renamed
    ));
    // A term arena is not a declaration, even under its own key.
    let mut with_term = decls.clone();
    with_term.remove(&w.d3);
    with_term.insert(w.s3, w.store.read(&w.s3).unwrap());
    let mut term_check = check.clone();
    term_check.dependencies.remove(&w.d3);
    term_check.dependencies.insert(w.s3);
    let term_judgment = w.store.get::<JudgmentV1>(&w.judge(&term_check)).unwrap();
    let built = Evidence::new(
        term_judgment,
        issuer.clone(),
        term_check,
        claim.clone(),
        witness.clone(),
        &with_term,
    );
    assert!(
        matches!(&built, Err(EvidenceError::Get(GetError::WrongType { link, .. })) if *link == w.s3),
        "{built:?}"
    );
    // The sentence and proof are authenticated the same way.
    let mut wrong_proof = decls.clone();
    wrong_proof.insert(witness.proof, decls[&claim.sentence].clone());
    assert!(matches!(
        build(&wrong_proof),
        Err(EvidenceError::Binding {
            field: "witness.proof",
            ..
        })
    ));
    // Missing or extra keys are refused as before.
    for key in [w.d3, claim.sentence, witness.proof] {
        let mut missing = decls.clone();
        missing.remove(&key);
        assert!(matches!(build(&missing), Err(EvidenceError::Dependencies)));
    }
}

#[test]
fn dependencies_must_include_their_imports() {
    let w = Wiki::new();
    let mut lax = w.policy.clone();
    lax.require_fresh_dependencies = false;
    let context = w.v2();
    let before = snapshot(&w, &context);
    // le_trans4's proof imports le_trans3, but the check does not report it at all.
    let hidden = w.check(w.c4, w.w4, &[w.alpha, w.le, w.le_trans], &[]);
    for policy in [&w.policy, &lax] {
        let rejection = admit(policy, &w.evidence(w.judge(&hidden)), &context).unwrap_err();
        assert!(
            matches!(rejection, Rejection::OpenDependencies { decl, import } if decl == w.store.get::<WitnessV1>(&w.w4).unwrap().proof && import == w.d3),
            "{rejection:?}"
        );
    }
    assert_eq!(snapshot(&w, &context), before);
    // le_trans4 whose statement mentions le_trans3; P uses it but does not report le_trans3.
    let d4 = w
        .store
        .put_value(&with_decl(
            &term(&[w.alpha, w.le, w.d3], 50),
            "theorem",
            &["Wiki", "Order", "le_trans4"],
        ))
        .unwrap();
    let c5 = claim(
        &w,
        w.order,
        w.store.put_value(&term(&[w.alpha, w.le], 51)).unwrap(),
    );
    let w5 = witness(&w, c5, &[w.alpha, w.le, d4], 52);
    let l4 = claim(
        &w,
        w.order,
        w.store
            .put_value(&term(&[w.alpha, w.le, w.d3], 50))
            .unwrap(),
    );
    let open = w.check(c5, w5, &[w.alpha, w.le, d4], &[l4]);
    // L2 = le_trans4's own claim mentions le_trans3: a check of it that omits le_trans3 is
    // refused (through the claim's sentence), so L2 too is admitted only after L1.
    let mut context = context;
    context.add_claim(l4);
    let lw = witness(&w, l4, &[w.alpha, w.le, w.le_trans], 53);
    let l4_hidden = w.check(l4, lw, &[w.alpha, w.le, w.le_trans], &[]);
    let rejection = admit(&lax, &w.evidence(w.judge(&l4_hidden)), &context).unwrap_err();
    assert!(
        matches!(rejection, Rejection::OpenDependencies { decl, import } if decl == w.store.get::<ClaimV1>(&l4).unwrap().sentence && import == w.d3),
        "{rejection:?}"
    );
    let l4_check = w.check(l4, lw, &[w.alpha, w.le, w.le_trans, w.d3], &[]);
    let rejection = admit(&lax, &w.evidence(w.judge(&l4_check)), &context).unwrap_err();
    assert!(
        matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims == &[w.c3]),
        "{rejection:?}"
    );
    let before = snapshot(&w, &context);
    for policy in [&w.policy, &lax] {
        let rejection = admit(policy, &w.evidence(w.judge(&open)), &context).unwrap_err();
        assert!(
            matches!(rejection, Rejection::OpenDependencies { decl, import } if decl == d4 && import == w.d3),
            "{rejection:?}"
        );
    }
    assert_eq!(snapshot(&w, &context), before);
    // Reporting it makes le_trans3 a used lemma whose claim must be admitted too.
    let closed = w.check(c5, w5, &[w.alpha, w.le, d4, w.d3], &[l4]);
    let rejection = admit(&lax, &w.evidence(w.judge(&closed)), &context).unwrap_err();
    assert!(
        matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims.contains(&w.c3) && claims.contains(&l4)),
        "{rejection:?}"
    );
}

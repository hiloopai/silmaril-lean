//! Admission: every rejection reason, replay order, snapshots and replay.

use std::collections::BTreeSet;

use super::fixture::{Wiki, epoch_of, names, term, with_decl};
use crate::*;

fn reject(w: &Wiki, check: &CheckV1, context: &AdmissionContext) -> Rejection {
    admit(&w.policy, &w.evidence(w.judge(check)), context).unwrap_err()
}

#[test]
fn admits_and_builds_a_snapshot() {
    let w = Wiki::new();
    let mut context = w.v2();
    for check in [w.k3a(), w.kr2(), w.k4()] {
        let admitted = admit(&w.policy, &w.evidence(w.judge(&check)), &context).unwrap();
        assert_eq!(admitted.claim(), check.claim);
        assert_eq!(admitted.policy(), w.policy_link);
        context.record(admitted).unwrap();
    }
    // A second witness for the same claim is admitted alongside the first.
    let k3b = w.check(w.c3, w.w3b, &[w.alpha, w.le, w.le_trans], &[]);
    let admitted = admit(&w.policy, &w.evidence(w.judge(&k3b)), &context).unwrap();
    assert_eq!((admitted.claim(), admitted.witness()), (w.c3, w.w3b));
    context.record(admitted).unwrap();
    // A rejected check is listed for inspection, not admitted.
    let mut failed = w.check(w.c4, w.w3a, &[], &[]);
    failed.outcome = Outcome::Rejected;
    failed.report.error = Some("type mismatch".into());
    context.add_check(w.store.put(&failed).unwrap());
    let snapshot = context.snapshot(w.receipt, w.policy_link, None).unwrap();
    assert_eq!(snapshot.admitted.len(), 4);
    assert_eq!(snapshot.checks.len(), 5);
    assert!(matches!(
        context.snapshot(w.receipt, w.logic, None),
        Err(SnapshotError::Policy { .. })
    ));
    let link = w.store.put(&snapshot).unwrap();
    let replayed = replay(&w.store, &link, &w.policy).unwrap();
    assert!(replayed.rejected.is_empty(), "{:?}", replayed.rejected);
    assert_eq!(replayed.context.entries(), &snapshot.admitted);
    assert!(replayed.context.is_admitted(&w.c4));
    // A consumer that trusts no issuer admits nothing from the same snapshot.
    let mut skeptic = w.policy.clone();
    skeptic.issuers.clear();
    let replayed = replay(&w.store, &link, &skeptic).unwrap();
    assert_eq!(replayed.rejected.len(), 4);
    assert!(
        replayed
            .rejected
            .iter()
            .all(|(_, rejection)| matches!(rejection, Rejection::UnknownIssuer { .. }))
    );
}

#[test]
fn replay_order_needs_lemmas_first() {
    let w = Wiki::new();
    let mut context = w.v2();
    let k4 = w.evidence(w.judge(&w.k4()));
    let rejection = admit(&w.policy, &k4, &context).unwrap_err();
    assert!(matches!(&rejection, Rejection::UnsatisfiedAssumption { claims } if claims == &[w.c3]));
    // Independent claims replay in either order.
    for check in [w.kr2(), w.k3a()] {
        context
            .record(admit(&w.policy, &w.evidence(w.judge(&check)), &context).unwrap())
            .unwrap();
    }
    context
        .record(admit(&w.policy, &k4, &context).unwrap())
        .unwrap();
    let mut other = w.v2();
    for check in [w.k3a(), w.kr2()] {
        other
            .record(admit(&w.policy, &w.evidence(w.judge(&check)), &other).unwrap())
            .unwrap();
    }
    other
        .record(admit(&w.policy, &k4, &other).unwrap())
        .unwrap();
    assert_eq!(other.entries(), context.entries());
}

#[test]
fn unknown_issuer_and_bad_signature() {
    let w = Wiki::new();
    let context = w.v2();
    let stranger = SigningKey::from_bytes(&[7; 32]);
    let stranger_issuer = w
        .store
        .put(&issuer_record("stranger", &stranger.verifying_key()))
        .unwrap();
    let judgment = w.judge_as(&stranger, stranger_issuer, &w.k3a(), w.order);
    let rejection = admit(&w.policy, &w.evidence(judgment), &context).unwrap_err();
    assert!(matches!(rejection, Rejection::UnknownIssuer { issuer } if issuer == stranger_issuer));
    // Claiming to be the trusted issuer without its key.
    let forged = w.judge_as(&stranger, w.issuer, &w.k3a(), w.order);
    let rejection = admit(&w.policy, &w.evidence(forged), &context).unwrap_err();
    assert!(matches!(
        rejection,
        Rejection::BadSignature {
            source: SignatureError::Invalid(_),
            ..
        }
    ));
    let mut flipped = w.store.get::<JudgmentV1>(&w.judge(&w.k3a())).unwrap();
    flipped.signature[63] ^= 0x10;
    let flipped = w.store.put(&flipped).unwrap();
    let rejection = admit(&w.policy, &w.evidence(flipped), &context).unwrap_err();
    assert!(matches!(rejection, Rejection::BadSignature { .. }));
}

#[test]
fn binding_rejections() {
    let w = Wiki::new();
    let context = w.v2();
    // Judgment context is not the claim's theory.
    let judgment = w.judge_as(&w.key, w.issuer, &w.kr2(), w.rel1);
    let rejection = admit(&w.policy, &w.evidence(judgment), &context).unwrap_err();
    assert!(
        matches!(rejection, Rejection::ContextMismatch { context, theory } if context == w.rel1 && theory == w.rel2)
    );
    // The witness is for another claim.
    let mismatch = w.check(w.c3, w.w4, &[w.alpha, w.le, w.le_trans], &[]);
    assert!(matches!(
        reject(&w, &mismatch, &context),
        Rejection::ClaimWitnessMismatch { check_claim, witness_claim } if check_claim == w.c3 && witness_claim == w.c4
    ));
    // Another logic.
    let mut policy = w.policy.clone();
    policy.logic = w.order;
    let rejection = admit(&policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap_err();
    assert!(matches!(rejection, Rejection::LogicMismatch { .. }));
}

#[test]
fn outcome_epoch_and_axiom_rejections() {
    let w = Wiki::new();
    let context = w.v2();
    let mut rejected = w.k3a();
    rejected.outcome = Outcome::Rejected;
    rejected.report.error = Some("type mismatch".into());
    assert!(matches!(
        reject(&w, &rejected, &context),
        Rejection::NotAccepted {
            outcome: Outcome::Rejected,
            error: Some(_)
        }
    ));
    let other = epoch_of(&w.store, b"another checker", w.logic, 1, [w.w3a]);
    let mut foreign = w.k3a();
    foreign.checker = other.manifest();
    assert!(
        matches!(reject(&w, &foreign, &context), Rejection::WrongEpoch { check, .. } if check == other.manifest())
    );
    // The policy's epoch is not the active one.
    let upgraded = AdmissionContext::new(&other);
    assert!(
        matches!(reject(&w, &w.k3a(), &upgraded), Rejection::WrongEpoch { active, .. } if active == other.manifest())
    );
    let mut classical = w.k3a();
    classical
        .report
        .axioms_used
        .insert("Classical.choice".into());
    assert!(matches!(
        reject(&w, &classical, &context),
        Rejection::UnpermittedAxiom { axioms } if axioms == ["Classical.choice"]
    ));
    // The policy permits it but the check's configuration did not.
    let mut policy = w.policy.clone();
    policy.permitted_axioms.insert("Classical.choice".into());
    let evidence = w.evidence(w.judge(&classical));
    assert!(matches!(
        admit(&policy, &evidence, &context),
        Err(Rejection::UnpermittedAxiom { .. })
    ));
    classical
        .config
        .permitted_axioms
        .insert("Classical.choice".into());
    admit(&policy, &w.evidence(w.judge(&classical)), &context).unwrap();
}

#[test]
fn stale_evidence_lists_changed_dependencies() {
    let w = Wiki::new();
    let context = w.v2();
    // The v1 check of R_swap, presented to the v2 snapshot.
    let rejection = reject(&w, &w.kr1(), &context);
    let Rejection::Stale {
        theory,
        dependencies,
    } = rejection
    else {
        panic!("{rejection:?}")
    };
    assert_eq!(theory, w.rel1);
    assert_eq!(
        dependencies,
        vec![StaleDependency {
            decl: w.r_symm1,
            name: names(&["Wiki", "Relation", "R_symm"]),
        }]
    );
    // A check that claims the v2 theory but used the v1 axiom.
    let v1_proof = w
        .store
        .put(&WitnessV1 {
            claim: w.cr2,
            proof: w.store.get::<WitnessV1>(&w.wr1).unwrap().proof,
        })
        .unwrap();
    let v1_deps = w.check(w.cr2, v1_proof, &[w.beta, w.r, w.r_symm1], &[]);
    assert!(matches!(
        reject(&w, &v1_deps, &context),
        Rejection::Stale { dependencies, .. } if dependencies.len() == 1 && dependencies[0].decl == w.r_symm1
    ));
    // Without fresh dependencies the v1 axiom is still refused: a primitive must be the
    // claim's theory's own declaration at its recorded CID. Permitting its name in the policy
    // and the check's configuration does not change that.
    let mut lax = w.policy.clone();
    lax.require_fresh_dependencies = false;
    let outside = |rejection: &Rejection| {
        matches!(
            rejection,
            Rejection::PrimitiveOutsideTheory { theory, primitives }
                if *theory == w.rel2
                    && primitives
                        == &[StaleDependency {
                            decl: w.r_symm1,
                            name: names(&["Wiki", "Relation", "R_symm"]),
                        }]
        )
    };
    let rejection = admit(&lax, &w.evidence(w.judge(&v1_deps)), &context).unwrap_err();
    assert!(outside(&rejection), "{rejection:?}");
    let mut permitted = v1_deps.clone();
    for permitted_axioms in [
        &mut lax.permitted_axioms,
        &mut permitted.config.permitted_axioms,
    ] {
        permitted_axioms.insert("Wiki.Relation.R_symm".into());
    }
    let before = context.entries().clone();
    let judgment = w.judge(&permitted);
    let substituted = w.evidence(judgment);
    let rejection = admit(&lax, &substituted, &context).unwrap_err();
    assert!(outside(&rejection), "{rejection:?}");
    assert_eq!(context.entries(), &before);
    // The same substitution published in a snapshot does not replay under the lax policy.
    let mut honest = w.v2();
    honest
        .record(admit(&w.policy, &w.evidence(w.judge(&w.kr2())), &honest).unwrap())
        .unwrap();
    let mut forged = honest.snapshot(w.receipt, w.policy_link, None).unwrap();
    forged.admitted.insert(AdmittedEntry {
        claim: permitted.claim,
        witness: permitted.witness,
        check: w.store.get::<JudgmentV1>(&judgment).unwrap().check,
        judgment,
    });
    forged.checks.insert(w.store.put(&permitted).unwrap());
    forged.judgments.insert(judgment);
    forged.witnesses.insert(permitted.witness);
    forged.claims.insert(permitted.claim);
    let link = w.store.put(&forged).unwrap();
    let replayed = replay(&w.store, &link, &lax).unwrap();
    assert_eq!(replayed.rejected.len(), 1, "{:?}", replayed.rejected);
    assert_eq!(replayed.rejected[0].0.judgment, judgment);
    assert!(outside(&replayed.rejected[0].1), "{:?}", replayed.rejected);
    assert_eq!(replayed.context.entries(), honest.entries());
    assert!(matches!(
        admit(&lax, &w.evidence(w.judge(&w.kr1())), &context),
        Err(Rejection::TheoryNotInContext { theory }) if theory == w.rel1
    ));
}

#[test]
fn a_changed_lemma_statement_is_stale() {
    let w = Wiki::new();
    let mut context = w.v2();
    context
        .record(admit(&w.policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap())
        .unwrap();
    // le_trans4 checked against an le_trans3 whose statement the snapshot no longer has.
    let old_sentence = term(&[w.alpha, w.le], 16);
    let old_decl = w
        .store
        .put_value(&with_decl(
            &old_sentence,
            "theorem",
            &["Wiki", "Order", "le_trans3"],
        ))
        .unwrap();
    let old_lemma = w
        .store
        .put(&ClaimV1 {
            logic: w.logic,
            theory: w.order,
            sentence: w.store.put_value(&old_sentence).unwrap(),
        })
        .unwrap();
    let witness = w
        .store
        .put(&WitnessV1 {
            claim: w.c4,
            proof: w
                .store
                .put_value(&term(&[w.alpha, w.le, w.le_trans, old_decl], 17))
                .unwrap(),
        })
        .unwrap();
    let check = w.check(
        w.c4,
        witness,
        &[w.alpha, w.le, w.le_trans, old_decl],
        &[old_lemma],
    );
    assert!(matches!(
        reject(&w, &check, &context),
        Rejection::Stale { dependencies, .. } if dependencies.len() == 1 && dependencies[0].decl == old_decl
    ));
    // A lemma declaration the check does not assume is stale too.
    let unassumed = w.check(w.c4, w.w4, &[w.alpha, w.le, w.le_trans, w.d3], &[]);
    assert!(matches!(
        reject(&w, &unassumed, &context),
        Rejection::Stale { .. }
    ));
}

#[test]
fn theory_not_in_context() {
    let w = Wiki::new();
    let context = w.v2();
    let extended = w
        .store
        .put(&TheoryV1 {
            logic: w.logic,
            decls: BTreeSet::from([w.alpha, w.le, w.le_trans, w.beta]),
        })
        .unwrap();
    let claim = w
        .store
        .put(&ClaimV1 {
            logic: w.logic,
            theory: extended,
            sentence: w.s3,
        })
        .unwrap();
    let witness = w
        .store
        .put(&WitnessV1 {
            claim,
            proof: w
                .store
                .put_value(&term(&[w.alpha, w.le, w.le_trans], 18))
                .unwrap(),
        })
        .unwrap();
    let check = w.check(claim, witness, &[w.alpha, w.le, w.le_trans], &[]);
    assert!(
        matches!(reject(&w, &check, &context), Rejection::TheoryNotInContext { theory } if theory == extended)
    );
}

#[test]
fn records_only_admissions_from_this_context() {
    let w = Wiki::new();
    let context = w.v2();
    let admitted = admit(&w.policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap();
    let other = epoch_of(&w.store, b"another checker", w.logic, 1, [w.w3a]);
    let mut elsewhere = AdmissionContext::new(&other);
    assert!(matches!(
        elsewhere.record(admitted.clone()),
        Err(RecordError::Epoch { .. })
    ));
    let mut bare = AdmissionContext::new(&w.epoch);
    assert!(matches!(
        bare.record(admitted.clone()),
        Err(RecordError::Theory { .. })
    ));
    let mut fresh = w.v2();
    let k4 = admit(&w.policy, &w.evidence(w.judge(&w.k4())), &{
        let mut ahead = w.v2();
        ahead.record(admitted.clone()).unwrap();
        ahead
    })
    .unwrap();
    assert!(matches!(fresh.record(k4), Err(RecordError::Assumption { claim }) if claim == w.c3));
    fresh.record(admitted).unwrap();
}

//! Checker runs, epochs and upgrade validation.

use std::collections::{BTreeMap, BTreeSet};

use super::fixture::{MockChecker, Wiki, epoch_of, epoch_with};
use crate::*;

fn honest(w: &Wiki) -> MockChecker {
    MockChecker {
        honest: BTreeSet::from([raw_link(b"wiki-checker v1"), raw_link(b"wiki-checker v2")]),
        valid: BTreeSet::from([w.w3a, w.wr2, w.w4]),
        deps: BTreeMap::from([(w.w4, BTreeSet::from([w.alpha, w.le, w.le_trans, w.d3]))]),
        ..MockChecker::default()
    }
}

fn corpus(w: &Wiki) -> Vec<Link> {
    vec![w.w3a, w.wr2, w.wbad]
}

/// The upgrade from `current` to `candidate` and an honest certificate for it.
fn propose(
    w: &Wiki,
    checker: &MockChecker,
    current: &CheckerEpoch,
    candidate: &CheckerEpoch,
) -> (UpgradeV1, CertificateV1) {
    let upgrade = UpgradeV1 {
        before: current.manifest(),
        after: candidate.manifest(),
    };
    let mut run = corpus_runner(&w.store, checker);
    // The candidate's corpus, additions included. An unresolvable addition gets a claimed
    // verdict anyway; validation must refuse it.
    let verdicts = candidate
        .corpus()
        .witnesses
        .iter()
        .map(|witness| {
            (
                *witness,
                run(candidate, witness, &current.corpus().config).unwrap_or(Outcome::Rejected),
            )
        })
        .collect();
    let certificate = CertificateV1 {
        upgrade: upgrade.cid().unwrap(),
        verdicts,
    };
    (upgrade, certificate)
}

type Outcome_ = Result<Conformance, Refusal<RunError<super::fixture::Unresolved>>>;

fn validate(
    w: &Wiki,
    checker: &MockChecker,
    current: &CheckerEpoch,
    upgrade: &UpgradeV1,
    candidate: &CheckerEpoch,
    certificate: &CertificateV1,
) -> Outcome_ {
    validate_upgrade(
        current,
        upgrade,
        candidate,
        certificate,
        corpus_runner(&w.store, checker),
    )
}

#[test]
fn run_check_records_verdicts_and_assumptions() {
    let w = Wiki::new();
    let checker = honest(&w);
    let config = w.epoch.corpus().config.clone();
    let (link, check) = run_check(&w.store, &checker, &w.epoch, &w.w4, &config).unwrap();
    assert_eq!(w.store.get::<CheckV1>(&link).unwrap(), check);
    assert_eq!(
        (check.claim, check.outcome, check.checker),
        (w.c4, Outcome::Accepted, w.epoch.manifest())
    );
    assert_eq!(
        check.assumptions,
        BTreeSet::from([w.c3]),
        "le_trans3 used as a lemma"
    );
    assert!(check.dependencies.contains(&w.d3));
    // The same check admits once its lemma is admitted.
    let mut context = w.v2();
    context
        .record(admit(&w.policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap())
        .unwrap();
    let judgment = w
        .store
        .put(&sign_judgment(&w.key, w.issuer, link, w.order).unwrap())
        .unwrap();
    admit(&w.policy, &w.evidence(judgment), &context).unwrap();
    // A rejection is a record too.
    let (_, rejected) = run_check(&w.store, &checker, &w.epoch, &w.wbad, &config).unwrap();
    assert_eq!(
        (rejected.outcome, rejected.report.error.as_deref()),
        (Outcome::Rejected, Some("type mismatch"))
    );
    // An undecided check is not.
    let stuck = MockChecker {
        stuck: BTreeSet::from([w.w3b]),
        ..honest(&w)
    };
    let before = w.store.cas().len();
    assert!(matches!(
        run_check(&w.store, &stuck, &w.epoch, &w.w3b, &config),
        Err(RunError::Unresolved(_))
    ));
    assert_eq!(w.store.cas().len(), before);
}

/// The fixture's history: genesis `w.epoch`, governed by the fixture policy.
fn genesis(w: &Wiki) -> ActiveEpoch {
    ActiveEpoch::trust_genesis(w.epoch.clone(), w.policy.clone()).unwrap()
}

/// The active policy handed to `after`.
fn successor_policy(active: &ActiveEpoch, after: &CheckerEpoch) -> PolicyV1 {
    PolicyV1 {
        checker: after.manifest(),
        ..active.policy().clone()
    }
}

/// The test issuer's signed decision on `conformance` at `active`'s generation, with `edit`
/// applied before signing, stored with its successor policy. Returns the decision and its link.
fn decide(
    w: &Wiki,
    active: &ActiveEpoch,
    conformance: &Conformance,
    edit: impl FnOnce(&mut TransitionV1),
) -> (TransitionV1, PolicyV1, Link) {
    let successor = successor_policy(active, conformance.after());
    let mut decision = conformance.decision(
        w.issuer,
        active.policy_link(),
        active.generation(),
        w.store.put(&successor).unwrap(),
    );
    edit(&mut decision);
    let decision = sign_transition(&w.key, decision).unwrap();
    let link = w.store.put(&decision).unwrap();
    (decision, successor, link)
}

/// A conforming v2 successor of the genesis epoch.
fn conforming(w: &Wiki, checker: &MockChecker) -> (CheckerEpoch, UpgradeV1, Conformance) {
    let second = epoch_of(&w.store, b"wiki-checker v2", w.logic, 2, corpus(w));
    let (upgrade, certificate) = propose(w, checker, &w.epoch, &second);
    let conformance = validate(w, checker, &w.epoch, &upgrade, &second, &certificate).unwrap();
    (second, upgrade, conformance)
}

#[test]
fn installs_a_conforming_and_authorized_successor() {
    let w = Wiki::new();
    let checker = honest(&w);
    let loaded = CheckerEpoch::load(&w.store, &w.epoch.manifest()).unwrap();
    assert_eq!(loaded, w.epoch);
    let (second, upgrade, conformance) = conforming(&w, &checker);
    assert_eq!(
        (conformance.before(), conformance.upgrade()),
        (w.epoch.manifest(), upgrade.cid().unwrap())
    );
    let mut active = genesis(&w);
    let (_, successor, link) = decide(&w, &active, &conformance, |_| ());
    active
        .install_from(&w.store, 0, conformance.clone(), &link)
        .unwrap();
    assert_eq!(
        (active.manifest(), active.genesis(), active.generation()),
        (second.manifest(), w.epoch.manifest(), 1)
    );
    assert_eq!(active.upgrades(), &[upgrade.cid().unwrap()]);
    assert_eq!(active.decisions(), &[link]);
    assert_eq!(
        active.policy(),
        &successor,
        "the decision hands over governance"
    );
    // The same report and decision do not apply twice.
    let after = active.clone();
    assert!(matches!(
        active.install_from(&w.store, 0, conformance.clone(), &link),
        Err(InstallRefusal::StaleGeneration {
            expected: 0,
            actual: 1
        })
    ));
    assert!(matches!(
        active.install_from(&w.store, 1, conformance, &link),
        Err(InstallRefusal::WrongBase { .. })
    ));
    assert_eq!(active, after);
    // The governing policy must govern the genesis epoch.
    let mut stray = w.policy.clone();
    stray.checker = second.manifest();
    assert!(matches!(
        ActiveEpoch::trust_genesis(w.epoch.clone(), stray),
        Err(EpochError::Binding {
            field: "policy.checker",
            ..
        })
    ));
}

#[test]
fn conformance_without_a_decision_installs_nothing() {
    let w = Wiki::new();
    let checker = honest(&w);
    let (_, _, conformance) = conforming(&w, &checker);
    let mut active = genesis(&w);
    let before = active.clone();
    // No decision in the store.
    let absent = record_link(b"no transition decision was ever signed");
    assert!(matches!(
        active.install_from(&w.store, 0, conformance.clone(), &absent),
        Err(InstallRefusal::Get(_))
    ));
    // An unsigned decision.
    let (mut unsigned, successor, _) = decide(&w, &active, &conformance, |_| ());
    unsigned.signature = [0; 64];
    let issuer = test_issuer::record();
    assert!(matches!(
        active.install(0, conformance, &unsigned, &issuer, &successor),
        Err(InstallRefusal::Signature(SignatureError::Invalid(_)))
    ));
    assert_eq!(active, before, "epoch, policy and history unchanged");
}

#[test]
fn a_rejecting_decision_installs_nothing() {
    let w = Wiki::new();
    let checker = honest(&w);
    let (_, _, conformance) = conforming(&w, &checker);
    let mut active = genesis(&w);
    let before = active.clone();
    let (_, _, link) = decide(&w, &active, &conformance, |decision| {
        decision.outcome = Outcome::Rejected;
    });
    assert!(matches!(
        active.install_from(&w.store, 0, conformance, &link),
        Err(InstallRefusal::Declined { decision }) if decision == link
    ));
    assert_eq!(active, before);
}

#[test]
fn a_decision_by_an_issuer_the_old_policy_does_not_trust_installs_nothing() {
    let w = Wiki::new();
    let checker = honest(&w);
    let (_, _, conformance) = conforming(&w, &checker);
    let mut active = genesis(&w);
    let before = active.clone();
    let rogue_key = SigningKey::from_bytes(&[7; 32]);
    let rogue = issuer_record("rogue", &rogue_key.verifying_key());
    let rogue_link = w.store.put(&rogue).unwrap();
    let successor = successor_policy(&active, conformance.after());
    let signed_by_rogue = |policy: Link| {
        let decision =
            conformance.decision(rogue_link, policy, 0, w.store.put(&successor).unwrap());
        w.store
            .put(&sign_transition(&rogue_key, decision).unwrap())
            .unwrap()
    };
    // A validly signed decision under the active policy, by an issuer it does not list.
    let link = signed_by_rogue(active.policy_link());
    assert!(matches!(
        active.install_from(&w.store, 0, conformance.clone(), &link),
        Err(InstallRefusal::UntrustedIssuer { issuer, .. }) if issuer == rogue_link
    ));
    // Naming a policy that does trust it does not help: it is not the old epoch's policy.
    let mut lax = w.policy.clone();
    lax.issuers.insert(rogue_link);
    let link = signed_by_rogue(w.store.put(&lax).unwrap());
    assert!(matches!(
        active.install_from(&w.store, 0, conformance.clone(), &link),
        Err(InstallRefusal::WrongPolicy { .. })
    ));
    // Claiming a trusted issuer while signing with another key fails the signature.
    let mut forged =
        conformance.decision(w.issuer, active.policy_link(), 0, successor.cid().unwrap());
    forged = sign_transition(&rogue_key, forged).unwrap();
    assert!(matches!(
        active.install(0, conformance, &forged, &test_issuer::record(), &successor),
        Err(InstallRefusal::Signature(SignatureError::Invalid(_)))
    ));
    assert_eq!(active, before);
}

#[test]
fn a_decision_binds_the_exact_report_candidate_and_successor_policy() {
    let w = Wiki::new();
    let checker = honest(&w);
    let (_, _, conformance) = conforming(&w, &checker);
    // Another conforming candidate differing only in its ABI.
    let abi = epoch_with(
        &w.store,
        b"wiki-checker v2",
        b"wiki-checker abi v2",
        w.logic,
        2,
        w.epoch.corpus().clone(),
    );
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &abi);
    let other = validate(&w, &checker, &w.epoch, &upgrade, &abi, &certificate).unwrap();
    let mut active = genesis(&w);
    let before = active.clone();
    // A decision on one candidate does not install another.
    let (decision, _, _) = decide(&w, &active, &conformance, |_| ());
    let issuer = test_issuer::record();
    assert!(matches!(
        active.install(
            0,
            other.clone(),
            &decision,
            &issuer,
            &successor_policy(&active, other.after())
        ),
        Err(InstallRefusal::Binding {
            field: "transition.after",
            ..
        })
    ));
    // Each bound field is checked, even when the rest matches and the signature holds.
    let elsewhere = record_link(b"some other record");
    type Edit = fn(&mut TransitionV1, Link);
    let edits: [(&str, Edit); 4] = [
        ("transition.upgrade", |d, l| d.upgrade = l),
        ("transition.certificate", |d, l| d.certificate = l),
        ("transition.corpus", |d, l| d.corpus = l),
        ("transition.before", |d, l| d.before = l),
    ];
    for (field, edit) in edits {
        let (_, _, link) = decide(&w, &active, &conformance, |d| edit(d, elsewhere));
        match active.install_from(&w.store, 0, conformance.clone(), &link) {
            Err(InstallRefusal::Binding { field: actual, .. }) => assert_eq!(actual, field),
            other => panic!("{field}: {other:?}"),
        }
    }
    // The successor policy must be the one decided, and must govern the candidate.
    let (decision, successor, _) = decide(&w, &active, &conformance, |_| ());
    let mut swapped = successor.clone();
    swapped.issuers.clear();
    assert!(matches!(
        active.install(0, conformance.clone(), &decision, &issuer, &swapped),
        Err(InstallRefusal::Binding {
            field: "transition.successorPolicy",
            ..
        })
    ));
    let mut stray = successor;
    stray.checker = w.epoch.manifest();
    let stray_link = w.store.put(&stray).unwrap();
    let (_, _, link) = decide(&w, &active, &conformance, |d| {
        d.successor_policy = stray_link
    });
    assert!(matches!(
        active.install_from(&w.store, 0, conformance, &link),
        Err(InstallRefusal::Binding {
            field: "successorPolicy.checker",
            ..
        })
    ));
    assert_eq!(active, before);
}

#[test]
fn a_decision_applies_at_one_generation_only() {
    let w = Wiki::new();
    let checker = honest(&w);
    // A → B → A with equal state versions, then the generation-0 decision for A → B replayed.
    let b = epoch_of(&w.store, b"wiki-checker v2", w.logic, 1, corpus(&w));
    let (up_ab, cert_ab) = propose(&w, &checker, &w.epoch, &b);
    let ab = validate(&w, &checker, &w.epoch, &up_ab, &b, &cert_ab).unwrap();
    let (up_ba, cert_ba) = propose(&w, &checker, &b, &w.epoch);
    let ba = validate(&w, &checker, &b, &up_ba, &w.epoch, &cert_ba).unwrap();
    let mut active = genesis(&w);
    let (_, _, ab_decision) = decide(&w, &active, &ab, |_| ());
    active
        .install_from(&w.store, 0, ab.clone(), &ab_decision)
        .unwrap();
    // B's policy is the successor policy, which still lists the test issuer.
    let (_, ba_successor, ba_decision) = decide(&w, &active, &ba, |_| ());
    assert_eq!(ba_successor, w.policy, "back to A's original policy");
    active.install_from(&w.store, 1, ba, &ba_decision).unwrap();
    assert_eq!(
        (active.manifest(), active.policy_link(), active.generation()),
        (w.epoch.manifest(), w.policy_link, 2)
    );
    let before = active.clone();
    // Same manifest and policy as at generation 0, but the history moved on.
    assert!(matches!(
        active.install_from(&w.store, 0, ab.clone(), &ab_decision),
        Err(InstallRefusal::StaleGeneration {
            expected: 0,
            actual: 2
        })
    ));
    assert!(matches!(
        active.install_from(&w.store, 2, ab, &ab_decision),
        Err(InstallRefusal::DecisionGeneration {
            decided: 0,
            actual: 2
        })
    ));
    assert_eq!(active, before);
}

#[test]
fn corpus_additions_are_decided_before_promotion() {
    let w = Wiki::new();
    let checker = honest(&w);
    // An addition the current epoch cannot resolve is never promoted.
    let mut witnesses = corpus(&w);
    let nowhere = record_link(b"an unresolvable corpus witness");
    witnesses.push(nowhere);
    let grown = epoch_of(&w.store, b"wiki-checker v2", w.logic, 2, witnesses);
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &grown);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &grown, &certificate),
        Err(Refusal::Unresolved { epoch, witness, source: RunError::Get(_) })
            if epoch == w.epoch.manifest() && witness == nowhere
    ));
    // A resolvable addition is decided by both epochs and must be certified.
    let mut witnesses = corpus(&w);
    witnesses.push(w.w3b);
    let grown = epoch_of(&w.store, b"wiki-checker v2", w.logic, 2, witnesses);
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &grown);
    let conformance = validate(&w, &checker, &w.epoch, &upgrade, &grown, &certificate).unwrap();
    assert_eq!(conformance.corpus(), grown.state().corpus);
    // A certificate over only the current corpus does not cover the addition.
    let mut short = certificate.clone();
    short.verdicts.remove(&w.w3b);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &grown, &short),
        Err(Refusal::CertificateCoverage { missing, .. }) if missing == [w.w3b]
    ));
    let stuck = MockChecker {
        stuck: BTreeSet::from([w.w3b]),
        ..honest(&w)
    };
    assert!(matches!(
        validate(&w, &stuck, &w.epoch, &upgrade, &grown, &certificate),
        Err(Refusal::Unresolved { witness, .. }) if witness == w.w3b
    ));
}

#[test]
fn refuses_a_malicious_successor_without_transition() {
    let w = Wiki::new();
    let checker = honest(&w);
    let active = genesis(&w);
    let malicious = epoch_of(&w.store, b"accept everything", w.logic, 2, corpus(&w));
    let (upgrade, honest_certificate) = propose(&w, &checker, &w.epoch, &malicious);
    let refusal = validate(
        &w,
        &checker,
        active.current(),
        &upgrade,
        &malicious,
        &honest_certificate,
    )
    .unwrap_err();
    assert!(matches!(
        refusal,
        Refusal::Nonconforming { witness, current: Outcome::Rejected, candidate: Outcome::Accepted } if witness == w.wbad
    ));
    // A certificate that lies to look conforming changes nothing: verdicts are recomputed.
    let mut lying = honest_certificate.clone();
    lying.verdicts.insert(w.wbad, Outcome::Rejected);
    let refusal =
        validate(&w, &checker, active.current(), &upgrade, &malicious, &lying).unwrap_err();
    assert!(matches!(refusal, Refusal::Nonconforming { .. }));
    assert_eq!(active.manifest(), w.epoch.manifest(), "no transition");
    assert!(active.upgrades().is_empty());
    // A lying certificate for an honest candidate is refused too.
    let second = epoch_of(&w.store, b"wiki-checker v2", w.logic, 2, corpus(&w));
    let (upgrade, mut certificate) = propose(&w, &checker, &w.epoch, &second);
    certificate.verdicts.insert(w.wbad, Outcome::Accepted);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &second, &certificate),
        Err(Refusal::CertificateFalse { witness, claimed: Outcome::Accepted, actual: Outcome::Rejected }) if witness == w.wbad
    ));
    let _ = active.current();
}

#[test]
fn binds_manifests_theory_state_and_corpus() {
    let w = Wiki::new();
    let checker = honest(&w);
    let second = epoch_of(&w.store, b"wiki-checker v2", w.logic, 2, corpus(&w));
    let third = epoch_of(&w.store, b"wiki-checker v2", w.logic, 3, corpus(&w));
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &second);
    assert!(matches!(
        validate(&w, &checker, &second, &upgrade, &second, &certificate),
        Err(Refusal::WrongBase { .. })
    ));
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &third, &certificate),
        Err(Refusal::CandidateMismatch { .. })
    ));
    let (other_upgrade, _) = propose(&w, &checker, &w.epoch, &third);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &other_upgrade, &third, &certificate),
        Err(Refusal::CertificateMismatch { .. })
    ));
    let other_theory = epoch_of(&w.store, b"wiki-checker v2", w.order, 2, corpus(&w));
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &other_theory);
    assert!(matches!(
        validate(
            &w,
            &checker,
            &w.epoch,
            &upgrade,
            &other_theory,
            &certificate
        ),
        Err(Refusal::TheoryChange { .. })
    ));
    let older = epoch_of(&w.store, b"wiki-checker v2", w.logic, 0, corpus(&w));
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &older);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &older, &certificate),
        Err(Refusal::StateRegression {
            before: 1,
            after: 0
        })
    ));
    let smaller = epoch_of(&w.store, b"wiki-checker v2", w.logic, 2, [w.w3a, w.wr2]);
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &smaller);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &smaller, &certificate),
        Err(Refusal::CorpusWeakened { missing, config_changed: false }) if missing == [w.wbad]
    ));
    let mut cheap = w.epoch.corpus().clone();
    cheap.config.fuel = 1;
    let cheap = epoch_with(
        &w.store,
        b"wiki-checker v2",
        b"wiki-checker abi v1",
        w.logic,
        2,
        cheap,
    );
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &cheap);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &cheap, &certificate),
        Err(Refusal::CorpusWeakened {
            config_changed: true,
            ..
        })
    ));
    let (upgrade, mut certificate) = propose(&w, &checker, &w.epoch, &second);
    certificate.verdicts.remove(&w.wbad);
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &upgrade, &second, &certificate),
        Err(Refusal::CertificateCoverage { missing, .. }) if missing == [w.wbad]
    ));
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &second);
    let stuck = MockChecker {
        stuck: BTreeSet::from([w.wbad]),
        ..honest(&w)
    };
    assert!(matches!(
        validate(&w, &stuck, &w.epoch, &upgrade, &second, &certificate),
        Err(Refusal::Unresolved { witness, source: RunError::Unresolved(_), .. }) if witness == w.wbad
    ));
}

#[test]
fn changing_only_the_abi_changes_the_upgrade() {
    let w = Wiki::new();
    let checker = honest(&w);
    let corpus = w.epoch.corpus().clone();
    let second = epoch_with(
        &w.store,
        b"wiki-checker v2",
        b"wiki-checker abi v1",
        w.logic,
        2,
        corpus.clone(),
    );
    let abi = epoch_with(
        &w.store,
        b"wiki-checker v2",
        b"wiki-checker abi v2",
        w.logic,
        2,
        corpus,
    );
    assert_ne!(second.manifest(), abi.manifest());
    let (upgrade, certificate) = propose(&w, &checker, &w.epoch, &second);
    let (abi_upgrade, _) = propose(&w, &checker, &w.epoch, &abi);
    assert_ne!(upgrade.cid().unwrap(), abi_upgrade.cid().unwrap());
    assert!(matches!(
        validate(&w, &checker, &w.epoch, &abi_upgrade, &abi, &certificate),
        Err(Refusal::CertificateMismatch { .. })
    ));
    validate(&w, &checker, &w.epoch, &upgrade, &second, &certificate).unwrap();
}

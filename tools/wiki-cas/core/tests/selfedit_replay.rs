//! Frozen executable replay of the historical Lean self-edit fixture.
//!
//! Part one transcribes the toy model (`Manifest Nat`, `check`, `meaning`, `Install`) and
//! asserts the facts the Lean file proves. Lean proves `Sound` for all claims; here soundness is
//! checked on a finite sample, which is a test, not a proof.
//!
//! Part two runs the same history through `wiki_core::validate_upgrade` with real `checkerV1`
//! records: code ids 0 and 1 are the checked implementation and other ids accept everything,
//! exactly as the toy `check` decides equations. The toy's `after.code ≤ 1` premise becomes
//! conformance on a corpus that contains the false equation `0 = 1`. For every current epoch the
//! toy calls sound, the real validator accepts exactly the upgrades the toy `check` accepts.
//! Conformance is only evidence: each install here is also authorized by a signed `transitionV1`
//! decision of the (test-only) issuer the replaced epoch's policy trusts.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::convert::Infallible;

use covalence_cas_memory::MemoryCas;
use wiki_core::{
    ARENA_TYPE, ActiveEpoch, CertificateV1, CheckConfig, CheckerEpoch, CheckerV1, ClaimV1,
    Conformance, CorpusV1, Link, LogicV1, Outcome, PolicyV1, Record, Refusal, StateV1, Store,
    UpgradeV1, WitnessV1, record_link, sign_transition, test_issuer, validate_upgrade,
};

// ---- Part one: the toy model, transcribed from SelfEditTest.lean.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Manifest {
    code: u64,
    abi: u64,
    theory: u64,
    semantics: u64,
    schema: u64,
    state: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Claim {
    Equation(u64, u64),
    Upgrade(Manifest, Manifest),
}

/// `def check (epoch : Manifest Nat) : Claim → Bool`.
fn check(epoch: &Manifest, claim: &Claim) -> bool {
    match claim {
        Claim::Equation(left, right) => epoch.code > 1 || left == right,
        Claim::Upgrade(before, after) => {
            epoch.code > 1 || (epoch == before && after.code <= 1 && before.state <= after.state)
        }
    }
}

/// `def meaning (theory : Nat) : Claim → Prop` (decidable here).
fn meaning(theory: u64, claim: &Claim) -> bool {
    match claim {
        Claim::Equation(left, right) => left == right,
        Claim::Upgrade(before, after) => {
            before.theory == theory && after.code <= 1 && before.state <= after.state
        }
    }
}

/// `model.Install before after`: the certificate is `()`, so this is `check before (upgrade
/// before after)`.
fn install(before: &Manifest, after: &Manifest) -> bool {
    check(before, &Claim::Upgrade(*before, *after))
}

const INITIAL: Manifest = Manifest {
    code: 0,
    abi: 10,
    theory: 20,
    semantics: 30,
    schema: 40,
    state: 1,
};
const SECOND: Manifest = Manifest {
    code: 1,
    state: 2,
    ..INITIAL
};
const THIRD: Manifest = Manifest {
    code: 0,
    state: 3,
    ..SECOND
};
const MALICIOUS: Manifest = Manifest { code: 2, ..SECOND };
const SECOND_ABI: Manifest = Manifest { abi: 11, ..SECOND };
const ALL: [Manifest; 5] = [INITIAL, SECOND, THIRD, MALICIOUS, SECOND_ABI];

fn sample() -> Vec<Claim> {
    let mut claims: Vec<Claim> = (0..4)
        .flat_map(|left| (0..4).map(move |right| Claim::Equation(left, right)))
        .collect();
    for before in ALL {
        for after in ALL {
            claims.push(Claim::Upgrade(before, after));
        }
    }
    claims
}

/// `model.Safe epoch` on the sample: accepted claims mean what they say, and `1 ≤ state`.
fn safe_on_sample(epoch: &Manifest) -> bool {
    sample()
        .iter()
        .all(|claim| !check(epoch, claim) || meaning(epoch.theory, claim))
        && 1 <= epoch.state
}

#[test]
fn toy_model_facts() {
    assert!(safe_on_sample(&INITIAL), "initial_safe");
    assert!(install(&INITIAL, &SECOND), "first_install");
    assert!(install(&SECOND, &THIRD), "second_install");
    // history : Installs initial third, and the chain preserves Safe.
    assert!(safe_on_sample(&SECOND) && safe_on_sample(&THIRD));
    assert!(
        !check(&THIRD, &Claim::Equation(0, 1)),
        "third rejects 0 = 1"
    );
    assert!(
        !install(&SECOND, &MALICIOUS),
        "the old checker rejects the malicious upgrade"
    );
    assert!(
        check(&MALICIOUS, &Claim::Equation(0, 1))
            && !meaning(MALICIOUS.theory, &Claim::Equation(0, 1)),
        "¬ model.Sound malicious"
    );
    assert_ne!(
        Claim::Upgrade(INITIAL, SECOND),
        Claim::Upgrade(INITIAL, SECOND_ABI),
        "changing only abi changes the upgrade claim"
    );
}

// ---- Part two: the same history through wiki-core.

struct Toy {
    store: Store<MemoryCas>,
    corpus: CorpusV1,
    equations: HashMap<Link, (u64, u64)>,
    manifests: HashMap<Link, Manifest>,
}

impl Toy {
    fn new() -> Toy {
        let store = Store::new(MemoryCas::default());
        let mut equations = HashMap::new();
        for (left, right) in [(0, 0), (0, 1), (1, 1), (2, 3)] {
            let claim = ClaimV1 {
                logic: record_link(b"toy arithmetic"),
                theory: record_link(b"toy theory 20"),
                sentence: record_link(format!("{left} = {right}").as_bytes()),
            };
            let witness = WitnessV1 {
                claim: claim.cid().unwrap(),
                proof: record_link(b"by computation"),
            };
            equations.insert(store.put(&witness).unwrap(), (left, right));
        }
        let corpus = CorpusV1 {
            config: CheckConfig {
                permitted_axioms: BTreeSet::new(),
                fuel: 1_000,
            },
            witnesses: equations.keys().copied().collect(),
        };
        Toy {
            store,
            corpus,
            equations,
            manifests: HashMap::new(),
        }
    }

    /// The `checkerV1` epoch standing for a toy manifest: each id is a distinct blob or record.
    fn epoch(&mut self, manifest: &Manifest) -> CheckerEpoch {
        let raw = |field: &str, id: u64| {
            self.store
                .put_raw(format!("toy {field} {id}").into_bytes())
                .unwrap()
        };
        let theory = self
            .store
            .put(&LogicV1 {
                name: format!("toy-theory-{}", manifest.theory),
                profile: "selfedit-toy".into(),
                arena: ARENA_TYPE.into(),
                features: BTreeMap::new(),
            })
            .unwrap();
        let state = StateV1 {
            version: manifest.state,
            corpus: self.store.put(&self.corpus).unwrap(),
        };
        let checker = CheckerV1 {
            code: raw("code", manifest.code),
            abi: raw("abi", manifest.abi),
            theory,
            semantics: raw("semantics", manifest.semantics),
            schema: raw("schema", manifest.schema),
            state: self.store.put(&state).unwrap(),
        };
        let epoch = CheckerEpoch::new(checker, state, self.corpus.clone()).unwrap();
        self.manifests.insert(epoch.manifest(), *manifest);
        epoch
    }

    /// The runner: the toy `check` on the corpus equation, for the epoch's toy manifest.
    fn run(&self, epoch: &CheckerEpoch, witness: &Link) -> Outcome {
        let (left, right) = self.equations[witness];
        if check(
            &self.manifests[&epoch.manifest()],
            &Claim::Equation(left, right),
        ) {
            Outcome::Accepted
        } else {
            Outcome::Rejected
        }
    }

    fn runner(
        &self,
    ) -> impl FnMut(&CheckerEpoch, &Link, &CheckConfig) -> Result<Outcome, Infallible> + '_ {
        |epoch, witness, _| Ok(self.run(epoch, witness))
    }

    /// `validate_upgrade` from `current` for `before → after`, with an honest certificate.
    fn validate(
        &mut self,
        current: &Manifest,
        before: &Manifest,
        after: &Manifest,
    ) -> Result<Conformance, Refusal<Infallible>> {
        let current = self.epoch(current);
        let before = self.epoch(before);
        let candidate = self.epoch(after);
        let upgrade = UpgradeV1 {
            before: before.manifest(),
            after: candidate.manifest(),
        };
        let certificate = CertificateV1 {
            upgrade: upgrade.cid().unwrap(),
            verdicts: current
                .corpus()
                .witnesses
                .iter()
                .map(|witness| (*witness, self.run(&candidate, witness)))
                .collect(),
        };
        validate_upgrade(&current, &upgrade, &candidate, &certificate, self.runner())
    }

    /// The policy governing `epoch`: the test issuer decides its transitions.
    fn policy(&self, epoch: &CheckerEpoch) -> PolicyV1 {
        PolicyV1 {
            logic: epoch.checker().theory,
            issuers: BTreeSet::from([self.store.put(&test_issuer::record()).unwrap()]),
            checker: epoch.manifest(),
            permitted_axioms: BTreeSet::new(),
            require_fresh_dependencies: true,
        }
    }

    /// Authorize `conformance` as the test issuer under `active`'s policy and install it.
    fn install(&self, active: &mut ActiveEpoch, conformance: Conformance) {
        let successor = self.policy(conformance.after());
        let issuer = self.store.put(&test_issuer::record()).unwrap();
        let decision = conformance.decision(
            issuer,
            active.policy_link(),
            active.generation(),
            self.store.put(&successor).unwrap(),
        );
        let decision = sign_transition(&test_issuer::signing_key(), decision).unwrap();
        let decision = self.store.put(&decision).unwrap();
        let generation = active.generation();
        active
            .install_from(&self.store, generation, conformance, &decision)
            .unwrap();
    }

    fn equation(&self, left: u64, right: u64) -> Link {
        *self
            .equations
            .iter()
            .find(|(_, equation)| **equation == (left, right))
            .unwrap()
            .0
    }
}

#[test]
fn real_validator_replays_the_examples() {
    let mut toy = Toy::new();
    let initial = toy.epoch(&INITIAL);
    let mut active = ActiveEpoch::trust_genesis(initial.clone(), toy.policy(&initial)).unwrap();
    let conformance = toy.validate(&INITIAL, &INITIAL, &SECOND).unwrap();
    toy.install(&mut active, conformance);
    let conformance = toy.validate(&SECOND, &SECOND, &THIRD).unwrap();
    toy.install(&mut active, conformance);
    let third = toy.epoch(&THIRD);
    assert_eq!(
        active.manifest(),
        third.manifest(),
        "history : Installs initial third"
    );
    assert_eq!(active.upgrades().len(), 2);
    let false_equation = toy.equation(0, 1);
    assert_eq!(
        toy.run(active.current(), &false_equation),
        Outcome::Rejected,
        "third rejects 0 = 1"
    );
    // The malicious candidate cannot be installed from second, even with an honest certificate
    // of its own permissive verdicts.
    let refusal = toy.validate(&SECOND, &SECOND, &MALICIOUS).unwrap_err();
    assert!(matches!(
        refusal,
        Refusal::Nonconforming { witness, current: Outcome::Rejected, candidate: Outcome::Accepted } if witness == false_equation
    ));
    let malicious = toy.epoch(&MALICIOUS);
    assert_eq!(
        toy.run(&malicious, &false_equation),
        Outcome::Accepted,
        "¬ Sound malicious"
    );
    // Changing only abi changes the upgrade statement.
    let initial = toy.epoch(&INITIAL).manifest();
    let second = toy.epoch(&SECOND).manifest();
    let second_abi = toy.epoch(&SECOND_ABI).manifest();
    let upgrade = |after| {
        UpgradeV1 {
            before: initial,
            after,
        }
        .cid()
        .unwrap()
    };
    assert_ne!(upgrade(second), upgrade(second_abi));
}

#[test]
fn real_validator_agrees_with_the_toy_check_on_sound_epochs() {
    let mut toy = Toy::new();
    for current in [INITIAL, SECOND, THIRD] {
        assert!(safe_on_sample(&current));
        for before in ALL {
            for after in ALL {
                let expected = check(&current, &Claim::Upgrade(before, after));
                let actual = toy.validate(&current, &before, &after);
                assert_eq!(
                    actual.is_ok(),
                    expected,
                    "{current:?} on {before:?} → {after:?}: {actual:?}"
                );
            }
        }
    }
}

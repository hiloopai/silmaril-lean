//! Checker epochs and certified successors: `Silmaril/Prototypes/Covalence/Hydrogen/SelfEdit.lean`
//! made executable.
//!
//! An [`ActiveEpoch`] starts from an explicitly trusted genesis and governing policy (the Lean
//! contract's `Safe initial` premise) and advances only through [`ActiveEpoch::install`], which
//! needs two separate things:
//!
//! 1. **Conformance evidence**, a [`Conformance`] report that only [`validate_upgrade`]
//!    constructs. A [`Refusal`] carries no report, so a refused upgrade performs no transition.
//! 2. **Authorization**, a signed `transitionV1` decision with outcome `accepted`, by an issuer
//!    the *replaced* epoch's governing policy trusts, binding exactly that report (replaced and
//!    candidate manifests, upgrade, certificate, candidate corpus), the policy it is decided
//!    under, the successor's policy, and the history generation it replaces. Installation also
//!    takes the generation the caller expects and refuses if the history moved (anti-ABA).
//!
//! Corpus agreement alone never installs anything: the report is evidence the issuer weighs,
//! not a decision.
//!
//! **What validation establishes.** Validation binds the exact old and new manifests (all six
//! fields, through the `upgradeV1` link), keeps the theory fixed (a theory change needs an
//! explicit interpretation, which is out of scope), keeps the state version monotone, keeps
//! every current corpus witness and the corpus configuration, and requires the candidate's
//! verdict on every witness of the *candidate's* corpus (the current corpus plus any additions)
//! to equal the current epoch's verdict, both computed by the supplied runner rather than read
//! from the certificate. An added witness the current epoch cannot resolve is refused, so it
//! can never be promoted into the pinned corpus. That is *conformance over a pinned corpus*:
//! executable evidence, not a soundness proof and not a proof of `UpgradeAdequate`. A candidate
//! that agrees on the corpus can still differ, or be unsound, elsewhere; the signed decision
//! records who accepted that risk.

use covalence_cas_trait::{Get, Put};

use crate::codec::SchemaError;
use crate::link::Link;
use crate::records::{
    CertificateV1, CheckConfig, CheckerV1, CorpusV1, IssuerV1, Outcome, PolicyV1, Record, StateV1,
    TransitionV1, UpgradeV1,
};
use crate::sign::{SignatureError, verify_transition};
use crate::store::{GetError, Store};

/// Why an epoch could not be assembled.
#[derive(Debug, thiserror::Error)]
pub enum EpochError {
    /// A record could not be read.
    #[error(transparent)]
    Get(#[from] GetError),
    /// A record is outside its schema.
    #[error(transparent)]
    Schema(#[from] SchemaError),
    /// A record is not the one its referrer links.
    #[error("{field} links {expected}, but the record supplied is {actual}")]
    Binding {
        /// The linking field.
        field: &'static str,
        /// The link in the referrer.
        expected: Link,
        /// The supplied record's link.
        actual: Link,
    },
}

/// A checker epoch: its manifest and the state and corpus the manifest links.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerEpoch {
    manifest: Link,
    checker: CheckerV1,
    state: StateV1,
    corpus: CorpusV1,
}

impl CheckerEpoch {
    /// Bind a manifest to its state and the state to its corpus.
    pub fn new(
        checker: CheckerV1,
        state: StateV1,
        corpus: CorpusV1,
    ) -> Result<CheckerEpoch, EpochError> {
        let bind = |field, expected: Link, actual: Link| {
            if expected == actual {
                Ok(())
            } else {
                Err(EpochError::Binding {
                    field,
                    expected,
                    actual,
                })
            }
        };
        bind("checker.state", checker.state, state.cid()?)?;
        bind("state.corpus", state.corpus, corpus.cid()?)?;
        Ok(CheckerEpoch {
            manifest: checker.cid()?,
            checker,
            state,
            corpus,
        })
    }

    /// Read an epoch from a store by its manifest link.
    pub fn load<C: Get + Put>(
        store: &Store<C>,
        manifest: &Link,
    ) -> Result<CheckerEpoch, EpochError> {
        let checker = store.get::<CheckerV1>(manifest)?;
        let state = store.get::<StateV1>(&checker.state)?;
        let corpus = store.get::<CorpusV1>(&state.corpus)?;
        CheckerEpoch::new(checker, state, corpus)
    }

    /// The manifest's link: the epoch's identity.
    pub fn manifest(&self) -> Link {
        self.manifest
    }

    /// The manifest.
    pub fn checker(&self) -> &CheckerV1 {
        &self.checker
    }

    /// The state.
    pub fn state(&self) -> &StateV1 {
        &self.state
    }

    /// The conformance corpus.
    pub fn corpus(&self) -> &CorpusV1 {
        &self.corpus
    }
}

/// Conformance evidence for one transition: the report [`validate_upgrade`] produces, and only
/// it constructs. It does not authorize installation by itself; [`ActiveEpoch::install`] also
/// needs a signed `transitionV1` decision binding it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conformance {
    before: Link,
    upgrade: Link,
    certificate: Link,
    corpus: Link,
    after: CheckerEpoch,
}

impl Conformance {
    /// The epoch replaced.
    pub fn before(&self) -> Link {
        self.before
    }

    /// The `upgradeV1` validated.
    pub fn upgrade(&self) -> Link {
        self.upgrade
    }

    /// The `certificateV1` validated.
    pub fn certificate(&self) -> Link {
        self.certificate
    }

    /// The candidate's `corpusV1`, every witness of which both epochs decided alike.
    pub fn corpus(&self) -> Link {
        self.corpus
    }

    /// The successor.
    pub fn after(&self) -> &CheckerEpoch {
        &self.after
    }

    /// An unsigned `accepted` decision for exactly this report at `generation`, decided under
    /// `policy` and handing governance to `successor_policy`. Sign it with
    /// [`sign_transition`](crate::sign_transition) as an issuer `policy` trusts.
    pub fn decision(
        &self,
        issuer: Link,
        policy: Link,
        generation: u64,
        successor_policy: Link,
    ) -> TransitionV1 {
        TransitionV1 {
            issuer,
            policy,
            generation,
            before: self.before,
            after: self.after.manifest,
            upgrade: self.upgrade,
            certificate: self.certificate,
            corpus: self.corpus,
            successor_policy,
            outcome: Outcome::Accepted,
            signature: [0; 64],
        }
    }
}

/// Why an upgrade is refused. The current epoch stays active.
#[derive(Debug, thiserror::Error)]
pub enum Refusal<E> {
    /// The upgrade replaces another epoch than the current one.
    #[error("upgrade replaces {before}, the current epoch is {current}")]
    WrongBase {
        /// The current manifest.
        current: Link,
        /// `upgrade.before`.
        before: Link,
    },
    /// The candidate is not the manifest the upgrade names.
    #[error("upgrade names {after}, the candidate is {candidate}")]
    CandidateMismatch {
        /// `upgrade.after`.
        after: Link,
        /// The candidate's manifest.
        candidate: Link,
    },
    /// The certificate certifies another upgrade.
    #[error("certificate is for {certified}, not {upgrade}")]
    CertificateMismatch {
        /// The upgrade's link.
        upgrade: Link,
        /// `certificate.upgrade`.
        certified: Link,
    },
    /// The candidate decides another theory; that needs an explicit interpretation.
    #[error("theory changes from {before} to {after}")]
    TheoryChange {
        /// The current theory.
        before: Link,
        /// The candidate's.
        after: Link,
    },
    /// The candidate's state version is lower.
    #[error("state version goes from {before} to {after}")]
    StateRegression {
        /// The current version.
        before: u64,
        /// The candidate's.
        after: u64,
    },
    /// The candidate drops corpus witnesses or changes the corpus configuration, which would
    /// weaken the next upgrade's conformance check.
    #[error("candidate corpus drops {} witnesses (config changed: {config_changed})", missing.len())]
    CorpusWeakened {
        /// Current corpus witnesses the candidate's corpus lacks.
        missing: Vec<Link>,
        /// Whether the corpus configuration differs.
        config_changed: bool,
    },
    /// The certificate's table is not exactly the candidate's corpus.
    #[error("certificate omits {} and adds {} corpus witnesses", missing.len(), extra.len())]
    CertificateCoverage {
        /// Candidate corpus witnesses without a claimed verdict.
        missing: Vec<Link>,
        /// Claimed verdicts for witnesses outside the corpus.
        extra: Vec<Link>,
    },
    /// The candidate's verdict differs from the current epoch's.
    #[error("on {witness} the current epoch says {current}, the candidate {candidate}")]
    Nonconforming {
        /// The corpus witness.
        witness: Link,
        /// The current epoch's verdict.
        current: Outcome,
        /// The candidate's verdict.
        candidate: Outcome,
    },
    /// The certificate claims a verdict the candidate does not give.
    #[error("certificate claims {claimed} on {witness}, the candidate gives {actual}")]
    CertificateFalse {
        /// The corpus witness.
        witness: Link,
        /// The certificate's claim.
        claimed: Outcome,
        /// The candidate's verdict.
        actual: Outcome,
    },
    /// A corpus check could not be decided.
    #[error("epoch {epoch} could not decide {witness}")]
    Unresolved {
        /// The epoch that ran.
        epoch: Link,
        /// The corpus witness.
        witness: Link,
        /// The runner's error.
        #[source]
        source: E,
    },
    /// The upgrade or certificate is outside its schema.
    #[error(transparent)]
    Schema(SchemaError),
}

/// Check that `candidate` conforms to `current` under `upgrade` and `certificate`, running both
/// epochs' code on every witness of the candidate's corpus (the current corpus plus additions)
/// through `run(epoch, witness, config)`. The certificate's verdicts are compared with the
/// recomputed ones, never trusted. The [`Conformance`] report is executable evidence over a
/// pinned corpus, not a soundness proof and not authorization: installing it needs a signed
/// decision ([`ActiveEpoch::install`]).
pub fn validate_upgrade<E>(
    current: &CheckerEpoch,
    upgrade: &UpgradeV1,
    candidate: &CheckerEpoch,
    certificate: &CertificateV1,
    mut run: impl FnMut(&CheckerEpoch, &Link, &CheckConfig) -> Result<Outcome, E>,
) -> Result<Conformance, Refusal<E>> {
    if upgrade.before != current.manifest {
        return Err(Refusal::WrongBase {
            current: current.manifest,
            before: upgrade.before,
        });
    }
    if upgrade.after != candidate.manifest {
        return Err(Refusal::CandidateMismatch {
            after: upgrade.after,
            candidate: candidate.manifest,
        });
    }
    let upgrade_link = upgrade.cid().map_err(Refusal::Schema)?;
    if certificate.upgrade != upgrade_link {
        return Err(Refusal::CertificateMismatch {
            upgrade: upgrade_link,
            certified: certificate.upgrade,
        });
    }
    if candidate.checker.theory != current.checker.theory {
        return Err(Refusal::TheoryChange {
            before: current.checker.theory,
            after: candidate.checker.theory,
        });
    }
    if candidate.state.version < current.state.version {
        return Err(Refusal::StateRegression {
            before: current.state.version,
            after: candidate.state.version,
        });
    }
    let corpus = &current.corpus;
    let missing: Vec<Link> = corpus
        .witnesses
        .difference(&candidate.corpus.witnesses)
        .copied()
        .collect();
    let config_changed = candidate.corpus.config != corpus.config;
    if !missing.is_empty() || config_changed {
        return Err(Refusal::CorpusWeakened {
            missing,
            config_changed,
        });
    }
    // Every witness the candidate pins, additions included, is decided by both epochs before it
    // can be promoted; an addition the current epoch cannot resolve is refused below.
    let pinned = &candidate.corpus.witnesses;
    let missing: Vec<Link> = pinned
        .iter()
        .filter(|witness| !certificate.verdicts.contains_key(*witness))
        .copied()
        .collect();
    let extra: Vec<Link> = certificate
        .verdicts
        .keys()
        .filter(|witness| !pinned.contains(*witness))
        .copied()
        .collect();
    if !missing.is_empty() || !extra.is_empty() {
        return Err(Refusal::CertificateCoverage { missing, extra });
    }
    for witness in pinned {
        let mut verdict = |epoch: &CheckerEpoch| {
            run(epoch, witness, &corpus.config).map_err(|source| Refusal::Unresolved {
                epoch: epoch.manifest,
                witness: *witness,
                source,
            })
        };
        let reference = verdict(current)?;
        let actual = verdict(candidate)?;
        if actual != reference {
            return Err(Refusal::Nonconforming {
                witness: *witness,
                current: reference,
                candidate: actual,
            });
        }
        let claimed = certificate.verdicts[witness];
        if claimed != actual {
            return Err(Refusal::CertificateFalse {
                witness: *witness,
                claimed,
                actual,
            });
        }
    }
    Ok(Conformance {
        before: current.manifest,
        upgrade: upgrade_link,
        certificate: certificate.cid().map_err(Refusal::Schema)?,
        corpus: candidate.state.corpus,
        after: candidate.clone(),
    })
}

/// Why [`ActiveEpoch::install`] refused. The active epoch, policy and history are unchanged.
#[derive(Debug, thiserror::Error)]
pub enum InstallRefusal {
    /// The caller expected another generation: the history moved since it looked.
    #[error("expected generation {expected}, the history is at {actual}")]
    StaleGeneration {
        /// The caller's expected generation.
        expected: u64,
        /// The active generation.
        actual: u64,
    },
    /// The decision was made for another point of the history (anti-ABA).
    #[error("decision is for generation {decided}, the history is at {actual}")]
    DecisionGeneration {
        /// `transition.generation`.
        decided: u64,
        /// The active generation.
        actual: u64,
    },
    /// The report replaces another epoch than the active one.
    #[error("install replaces {before}, the active epoch is {active}")]
    WrongBase {
        /// The epoch the report replaces.
        before: Link,
        /// The active epoch.
        active: Link,
    },
    /// The decision was made under another policy than the active epoch's.
    #[error("decision is under policy {decided}, the active policy is {active}")]
    WrongPolicy {
        /// `transition.policy`.
        decided: Link,
        /// The active policy.
        active: Link,
    },
    /// The decision's issuer is not trusted by the replaced epoch's policy.
    #[error("issuer {issuer} is not trusted by policy {policy}")]
    UntrustedIssuer {
        /// The issuer.
        issuer: Link,
        /// The active policy.
        policy: Link,
    },
    /// The decision's signature does not hold.
    #[error(transparent)]
    Signature(#[from] SignatureError),
    /// The decision, or the successor policy, binds something other than this transition.
    #[error("{field} is {actual}, but this transition needs {expected}")]
    Binding {
        /// The mismatched field.
        field: &'static str,
        /// What this transition needs.
        expected: Link,
        /// What the record has.
        actual: Link,
    },
    /// The issuer declined the transition.
    #[error("transition decision {decision} rejects the upgrade")]
    Declined {
        /// The decision's link.
        decision: Link,
    },
    /// A decision record could not be read.
    #[error(transparent)]
    Get(#[from] GetError),
    /// A record is outside its schema.
    #[error(transparent)]
    Schema(#[from] SchemaError),
}

/// The active checker epoch: a trusted genesis and governing policy, advanced by installs that
/// are both conforming and authorized (`SelfEdit.Model.Installs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActiveEpoch {
    genesis: Link,
    current: CheckerEpoch,
    policy: PolicyV1,
    policy_link: Link,
    upgrades: Vec<Link>,
    decisions: Vec<Link>,
}

impl ActiveEpoch {
    /// Trust `epoch` as the root of the history, governed by `policy`, whose issuers decide the
    /// first transition. This is a trust decision, not a check; `policy` must name `epoch`'s
    /// manifest and theory.
    pub fn trust_genesis(epoch: CheckerEpoch, policy: PolicyV1) -> Result<ActiveEpoch, EpochError> {
        let bind = |field, expected: Link, actual: Link| {
            if expected == actual {
                Ok(())
            } else {
                Err(EpochError::Binding {
                    field,
                    expected,
                    actual,
                })
            }
        };
        bind("policy.checker", epoch.manifest, policy.checker)?;
        bind("policy.logic", epoch.checker.theory, policy.logic)?;
        Ok(ActiveEpoch {
            genesis: epoch.manifest,
            current: epoch,
            policy_link: policy.cid()?,
            policy,
            upgrades: Vec::new(),
            decisions: Vec::new(),
        })
    }

    /// The active epoch.
    pub fn current(&self) -> &CheckerEpoch {
        &self.current
    }

    /// The active epoch's manifest link.
    pub fn manifest(&self) -> Link {
        self.current.manifest
    }

    /// The trusted genesis manifest.
    pub fn genesis(&self) -> Link {
        self.genesis
    }

    /// The policy governing the active epoch: its issuers decide the next transition.
    pub fn policy(&self) -> &PolicyV1 {
        &self.policy
    }

    /// The governing policy's link.
    pub fn policy_link(&self) -> Link {
        self.policy_link
    }

    /// The number of installs since genesis. A decision binds the generation it replaces.
    pub fn generation(&self) -> u64 {
        self.upgrades.len() as u64
    }

    /// The `upgradeV1` links installed since genesis, in order.
    pub fn upgrades(&self) -> &[Link] {
        &self.upgrades
    }

    /// The `transitionV1` decisions that authorized them, in order.
    pub fn decisions(&self) -> &[Link] {
        &self.decisions
    }

    /// Advance to `conformance`'s successor if the history is still at `expected_generation`
    /// and `transition` is an `accepted` decision, signed by `issuer`, which the active policy
    /// trusts, binding exactly this report, the active policy and generation, and
    /// `successor_policy` (which must govern the successor). Every check precedes the change:
    /// on refusal nothing changes.
    pub fn install(
        &mut self,
        expected_generation: u64,
        conformance: Conformance,
        transition: &TransitionV1,
        issuer: &IssuerV1,
        successor_policy: &PolicyV1,
    ) -> Result<(), InstallRefusal> {
        let generation = self.generation();
        if expected_generation != generation {
            return Err(InstallRefusal::StaleGeneration {
                expected: expected_generation,
                actual: generation,
            });
        }
        if conformance.before != self.current.manifest {
            return Err(InstallRefusal::WrongBase {
                before: conformance.before,
                active: self.current.manifest,
            });
        }
        if transition.policy != self.policy_link {
            return Err(InstallRefusal::WrongPolicy {
                decided: transition.policy,
                active: self.policy_link,
            });
        }
        if !self.policy.issuers.contains(&transition.issuer) {
            return Err(InstallRefusal::UntrustedIssuer {
                issuer: transition.issuer,
                policy: self.policy_link,
            });
        }
        verify_transition(issuer, transition)?;
        if transition.generation != generation {
            return Err(InstallRefusal::DecisionGeneration {
                decided: transition.generation,
                actual: generation,
            });
        }
        let after = &conformance.after;
        let successor_link = successor_policy.cid()?;
        for (field, expected, actual) in [
            ("transition.before", conformance.before, transition.before),
            ("transition.after", after.manifest, transition.after),
            (
                "transition.upgrade",
                conformance.upgrade,
                transition.upgrade,
            ),
            (
                "transition.certificate",
                conformance.certificate,
                transition.certificate,
            ),
            ("transition.corpus", conformance.corpus, transition.corpus),
            (
                "transition.successorPolicy",
                successor_link,
                transition.successor_policy,
            ),
            (
                "successorPolicy.checker",
                after.manifest,
                successor_policy.checker,
            ),
            (
                "successorPolicy.logic",
                after.checker.theory,
                successor_policy.logic,
            ),
        ] {
            if expected != actual {
                return Err(InstallRefusal::Binding {
                    field,
                    expected,
                    actual,
                });
            }
        }
        let decision = transition.cid()?;
        if transition.outcome != Outcome::Accepted {
            return Err(InstallRefusal::Declined { decision });
        }
        self.upgrades.push(conformance.upgrade);
        self.decisions.push(decision);
        self.current = conformance.after;
        self.policy = successor_policy.clone();
        self.policy_link = successor_link;
        Ok(())
    }

    /// [`ActiveEpoch::install`] with the decision, its issuer and the successor policy read
    /// (hash- and type-checked) from `store` by the decision's link. A decision that is not in
    /// the store refuses like any other.
    pub fn install_from<C: Get + Put>(
        &mut self,
        store: &Store<C>,
        expected_generation: u64,
        conformance: Conformance,
        transition: &Link,
    ) -> Result<(), InstallRefusal> {
        let transition = store.get::<TransitionV1>(transition)?;
        let issuer = store.get::<IssuerV1>(&transition.issuer)?;
        let successor_policy = store.get::<PolicyV1>(&transition.successor_policy)?;
        self.install(
            expected_generation,
            conformance,
            &transition,
            &issuer,
            &successor_policy,
        )
    }
}

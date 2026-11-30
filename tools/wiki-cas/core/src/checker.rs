//! The checker seam. A [`Checker`] runs an epoch's code on one claim and witness; `wiki-host`
//! implements it over the WASM checker (building `checkRequestV1` from the arena closure), and
//! tests implement it with tables. This crate never sees the wire request.
//!
//! Only `accepted` and `rejected` are verdicts. A check that could not be decided (missing
//! blocks, fuel exhaustion, a trap) is the checker's `Err`, and produces no check record.

use std::collections::BTreeSet;

use covalence_cas_trait::{Get, Put};

use crate::arena::{DeclKind, theorem_sentence};
use crate::codec::SchemaError;
use crate::epoch::CheckerEpoch;
use crate::link::Link;
use crate::records::{
    CheckConfig, CheckReport, CheckV1, ClaimV1, Expect, Outcome, Record, TheoryV1, WitnessV1,
};
use crate::store::{GetError, PutError, Store};

/// One check to run: the epoch, the claim with its theory, the witness and the configuration.
#[derive(Clone, Copy, Debug)]
pub struct CheckInput<'a> {
    /// The epoch whose code runs.
    pub epoch: &'a CheckerEpoch,
    /// The claim's link.
    pub claim_link: Link,
    /// The claim.
    pub claim: &'a ClaimV1,
    /// The claim's theory.
    pub theory: &'a TheoryV1,
    /// The witness's link.
    pub witness_link: Link,
    /// The witness.
    pub witness: &'a WitnessV1,
    /// The configuration.
    pub config: &'a CheckConfig,
}

/// A checker's verdict on one input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Accepted or rejected.
    pub outcome: Outcome,
    /// Why it rejected (rejections only).
    pub error: Option<String>,
    /// Axioms the proof depends on.
    pub axioms_used: BTreeSet<String>,
    /// Declaration arenas actually used, including theorem declarations used as lemmas.
    pub dependencies: BTreeSet<Link>,
}

/// Runs a checker epoch's code.
pub trait Checker {
    /// Why a check could not be decided. Never a verdict.
    type Error: std::error::Error + Send + Sync + 'static;

    /// Run `input.epoch`'s code on the input.
    fn check(&self, input: &CheckInput<'_>) -> Result<Verdict, Self::Error>;
}

/// Why [`run_check`] produced no check record.
#[derive(Debug, thiserror::Error)]
pub enum RunError<E> {
    /// A record could not be read.
    #[error(transparent)]
    Get(#[from] GetError),
    /// The check record could not be stored (including a verdict outside the schema, such as an
    /// accepted verdict with an error).
    #[error(transparent)]
    Put(#[from] PutError),
    /// A lemma declaration is invalid.
    #[error(transparent)]
    Schema(#[from] SchemaError),
    /// The checker could not decide.
    #[error("check unresolved")]
    Unresolved(#[source] E),
}

/// Load `witness`, its claim and theory, run `checker` under `epoch` and `config`, and store the
/// resulting `checkV1` (accepted or rejected). Each theorem declaration the verdict used becomes
/// an assumption, whether or not the theory lists it: the claim of its sentence in the same logic
/// and theory.
pub fn run_check<C: Get + Put, K: Checker>(
    store: &Store<C>,
    checker: &K,
    epoch: &CheckerEpoch,
    witness: &Link,
    config: &CheckConfig,
) -> Result<(Link, CheckV1), RunError<K::Error>> {
    let witness_record = store.get::<WitnessV1>(witness)?;
    let claim = store.get::<ClaimV1>(&witness_record.claim)?;
    let theory = store.get::<TheoryV1>(&claim.theory)?;
    let verdict = checker
        .check(&CheckInput {
            epoch,
            claim_link: witness_record.claim,
            claim: &claim,
            theory: &theory,
            witness_link: *witness,
            witness: &witness_record,
            config,
        })
        .map_err(RunError::Unresolved)?;
    let mut assumptions = BTreeSet::new();
    for decl in &verdict.dependencies {
        let (value, view) = store.get_arena(decl, Expect::DeclArena)?;
        if view
            .decl
            .is_some_and(|header| header.kind == DeclKind::Theorem)
        {
            let lemma = ClaimV1 {
                logic: claim.logic,
                theory: claim.theory,
                sentence: theorem_sentence(&value)?,
            };
            assumptions.insert(lemma.cid()?);
        }
    }
    let check = CheckV1 {
        claim: witness_record.claim,
        witness: *witness,
        checker: epoch.manifest(),
        config: config.clone(),
        assumptions,
        dependencies: verdict.dependencies,
        outcome: verdict.outcome,
        report: CheckReport {
            axioms_used: verdict.axioms_used,
            error: verdict.error,
        },
    };
    let link = store.put(&check)?;
    Ok((link, check))
}

/// An upgrade runner for [`validate_upgrade`](crate::epoch::validate_upgrade): runs any epoch's
/// code on a corpus witness through `checker`, reading the witness, claim and theory from
/// `store`.
pub fn corpus_runner<'a, C: Get + Put, K: Checker>(
    store: &'a Store<C>,
    checker: &'a K,
) -> impl FnMut(&CheckerEpoch, &Link, &CheckConfig) -> Result<Outcome, RunError<K::Error>> + 'a {
    move |epoch, witness, config| {
        let witness_record = store.get::<WitnessV1>(witness)?;
        let claim = store.get::<ClaimV1>(&witness_record.claim)?;
        let theory = store.get::<TheoryV1>(&claim.theory)?;
        let verdict = checker
            .check(&CheckInput {
                epoch,
                claim_link: witness_record.claim,
                claim: &claim,
                theory: &theory,
                witness_link: *witness,
                witness: &witness_record,
                config,
            })
            .map_err(RunError::Unresolved)?;
        Ok(verdict.outcome)
    }
}

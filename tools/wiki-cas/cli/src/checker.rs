//! wiki-core's checker seam backed by a content-addressed checker module run under wiki-host.
//! The module is read from the store by the epoch manifest's `code` link and checked against
//! that link before it runs; the request carries every arena block the kernel may read.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};

use covalence_cas_trait::{Get, Put};
use covalence_lib_data::Bytes;
use wiki_arena::{
    Arena,
    request::{CheckRequest, CheckResponse, Outcome as WireOutcome},
};
use wiki_core::{
    CheckConfig, CheckInput, Checker, CheckerEpoch, ClaimV1, Link, Outcome, Store, TheoryV1,
    Verdict, WitnessV1,
};

/// Why a check produced no verdict (never a rejection).
#[derive(Debug, thiserror::Error)]
pub enum CheckError {
    /// The store could not supply a block.
    #[error("store: {0}")]
    Store(String),
    /// An arena block is invalid.
    #[error("arena {link}: {reason}")]
    Arena {
        /// The block.
        link: Link,
        /// Why.
        reason: String,
    },
    /// The host refused or the module trapped without a kernel verdict, or fuel ran out.
    #[error("host: {0}")]
    Host(#[from] wiki_host::HostError),
    /// The module's response is malformed.
    #[error("response: {0}")]
    Response(String),
    /// The checker could not resolve every block it needed.
    #[error("unresolved: missing {0:?}")]
    Unresolved(Vec<String>),
}

/// One recorded run, for the evidence file.
#[derive(Clone, Debug)]
pub struct RunLog {
    /// The epoch manifest whose code ran.
    pub epoch: Link,
    /// The checked witness.
    pub witness: Link,
    /// Fuel consumed.
    pub fuel: u64,
    /// Whether a rejection came through the trap protocol.
    pub via_panic: bool,
    /// `accepted`, `rejected` or the unresolved error.
    pub outcome: String,
}

/// A [`Checker`] that runs each epoch's module from the store.
#[derive(Debug)]
pub struct WasmChecker<'s, C> {
    store: &'s Store<C>,
    log: RefCell<Vec<RunLog>>,
}

impl<'s, C: Get + Put> WasmChecker<'s, C> {
    /// A checker reading modules and arenas from `store`.
    pub fn new(store: &'s Store<C>) -> Self {
        WasmChecker {
            store,
            log: RefCell::new(Vec::new()),
        }
    }

    /// Every run so far.
    pub fn log(&self) -> Vec<RunLog> {
        self.log.borrow().clone()
    }

    /// The closure of arenas reachable from `roots` through imports, as checked block bytes.
    pub fn closure(
        &self,
        roots: impl IntoIterator<Item = Link>,
    ) -> Result<BTreeMap<Link, Bytes>, CheckError> {
        let mut blocks = BTreeMap::new();
        let mut stack: Vec<Link> = roots.into_iter().collect();
        while let Some(link) = stack.pop() {
            if blocks.contains_key(&link) {
                continue;
            }
            let bytes = self
                .store
                .read(&link)
                .map_err(|error| CheckError::Store(error.to_string()))?;
            let arena = Arena::decode(&bytes).map_err(|error| CheckError::Arena {
                link,
                reason: error.to_string(),
            })?;
            stack.extend(arena.imports().iter().copied());
            blocks.insert(link, bytes);
        }
        Ok(blocks)
    }

    /// Run `request` with the module named by `code` and a fuel budget.
    pub fn run_request(
        &self,
        code: &Link,
        request: &[u8],
        fuel: u64,
    ) -> Result<(CheckResponse, wiki_host::Run), CheckError> {
        let wasm = self
            .store
            .get_raw(code)
            .map_err(|error| CheckError::Store(error.to_string()))?;
        let module = wiki_host::Checker::new(&wasm, code)?;
        let run = module.check(request, fuel)?;
        let response = CheckResponse::decode(&run.response)
            .map_err(|error| CheckError::Response(error.to_string()))?;
        Ok((response, run))
    }

    /// Run a diagnostic by-name `request` (`CheckRequest::diagnostic_by_name`) with the module
    /// named by `code`. Its response is about another environment than the proof names: it shows
    /// what the kernel says, but it is never a verdict, a check record or admission evidence.
    pub fn diagnose_request(
        &self,
        code: &Link,
        request: &[u8],
        fuel: u64,
    ) -> Result<(CheckResponse, wiki_host::Run), CheckError> {
        let wasm = self
            .store
            .get_raw(code)
            .map_err(|error| CheckError::Store(error.to_string()))?;
        let module = wiki_host::Checker::new(&wasm, code)?;
        let run = module.diagnose(request, fuel)?.run;
        let response = CheckResponse::decode(&run.response)
            .map_err(|error| CheckError::Response(error.to_string()))?;
        Ok((response, run))
    }

    /// The diagnostic by-name recheck of `witness` under `epoch`: the request [`Checker::check`]
    /// builds, marked diagnostic. Never admissible evidence (see [`Self::diagnose_request`]).
    pub fn diagnose_witness(
        &self,
        epoch: &CheckerEpoch,
        witness: &Link,
        config: &CheckConfig,
    ) -> Result<CheckResponse, CheckError> {
        let get = |error: wiki_core::GetError| CheckError::Store(error.to_string());
        let witness = self.store.get::<WitnessV1>(witness).map_err(get)?;
        let claim = self.store.get::<ClaimV1>(&witness.claim).map_err(get)?;
        let theory = self.store.get::<TheoryV1>(&claim.theory).map_err(get)?;
        let blocks = self.closure(
            theory
                .decls
                .iter()
                .copied()
                .chain([claim.sentence, witness.proof]),
        )?;
        let request = CheckRequest::new(
            blocks.into_values(),
            theory.decls.iter().copied(),
            claim.sentence,
            witness.proof,
            config.permitted_axioms.iter().cloned(),
            None,
        )
        .diagnostic_by_name()
        .encode()
        .map_err(|error| CheckError::Response(error.to_string()))?;
        Ok(self
            .diagnose_request(&epoch.checker().code, &request, config.fuel)?
            .0)
    }
}

impl<C: Get + Put> Checker for WasmChecker<'_, C> {
    type Error = CheckError;

    fn check(&self, input: &CheckInput<'_>) -> Result<Verdict, CheckError> {
        let blocks = self.closure(
            input
                .theory
                .decls
                .iter()
                .copied()
                .chain([input.claim.sentence, input.witness.proof]),
        )?;
        let request = CheckRequest::new(
            blocks.into_values(),
            input.theory.decls.iter().copied(),
            input.claim.sentence,
            input.witness.proof,
            input.config.permitted_axioms.iter().cloned(),
            None,
        )
        .encode()
        .map_err(|error| CheckError::Response(error.to_string()))?;
        let code = input.epoch.checker().code;
        let (response, run) = match self.run_request(&code, &request, input.config.fuel) {
            Ok(done) => done,
            Err(error) => {
                self.log.borrow_mut().push(RunLog {
                    epoch: input.epoch.manifest(),
                    witness: input.witness_link,
                    fuel: 0,
                    via_panic: false,
                    outcome: format!("unresolved: {error}"),
                });
                return Err(error);
            }
        };
        let (outcome, error) = match response.outcome {
            WireOutcome::Accepted => (Outcome::Accepted, None),
            WireOutcome::Rejected { error } => (Outcome::Rejected, Some(error)),
            WireOutcome::Unresolved { missing } => {
                return Err(CheckError::Unresolved(
                    missing.iter().map(ToString::to_string).collect(),
                ));
            }
        };
        self.log.borrow_mut().push(RunLog {
            epoch: input.epoch.manifest(),
            witness: input.witness_link,
            fuel: run.fuel_consumed,
            via_panic: run.via_panic,
            outcome: match outcome {
                Outcome::Accepted => "accepted".into(),
                Outcome::Rejected => "rejected".into(),
            },
        });
        Ok(Verdict {
            outcome,
            error,
            axioms_used: response
                .axioms_used
                .into_iter()
                .collect::<BTreeSet<String>>(),
            dependencies: response
                .dependencies
                .into_iter()
                .collect::<BTreeSet<Link>>(),
        })
    }
}

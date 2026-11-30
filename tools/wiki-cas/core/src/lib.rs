//! category.wiki records, admission and checker epochs over a Covalence CAS (P10).
//!
//! - **Records** ([`Record`]): typed, closed DRISL maps under [`NAMESPACE`], with strict
//!   decoding and canonical encoding; links are BLAKE3 CIDv1 ([`Link`]).
//! - **Store** ([`Store`]): put a record, get it back hash-checked, codec-checked and
//!   type-checked, with missing, corrupt, malformed and wrong-type reads told apart ([`Fault`]).
//! - **Signing** ([`sign_judgment`], [`verify_judgment`]): Ed25519 over a judgment's DRISL bytes
//!   without its signature.
//! - **Admission** ([`admit`]): a policy turns signed evidence into an [`Admitted`] handle for a
//!   snapshot under construction ([`AdmissionContext`]), or a typed [`Rejection`].
//! - **Checker seam** ([`Checker`], [`run_check`]): a host runs an epoch's code; only accepted
//!   and rejected verdicts become `checkV1` records.
//! - **Epochs** ([`validate_upgrade`], [`ActiveEpoch`]): `SelfEdit.lean` made executable.
//!   Conformance over a pinned corpus ([`Conformance`]) is executable evidence, not a soundness
//!   proof or a proof of `UpgradeAdequate`, and never authorizes an upgrade by itself:
//!   [`ActiveEpoch::install`] also requires a signed `transitionV1` decision by an issuer the
//!   replaced epoch's policy trusts, bound to the exact transition and history generation.
//! - **Snapshots** ([`AdmissionContext::snapshot`], [`walk`], [`replay`]): build a `snapshotV1`,
//!   walk its closure within a budget, and re-admit its evidence under a consumer's policy.
//!
//! The crate builds for `wasm32-unknown-unknown`; it uses no clock, threads or OS randomness.
#![forbid(unsafe_code)]
// Errors carry the 36-byte links they concern, inline; they are cold paths.
#![allow(clippy::result_large_err)]

mod admit;
mod arena;
mod checker;
mod codec;
mod epoch;
mod link;
mod records;
mod sign;
mod store;
mod walk;

pub use admit::{
    AddTheoryError, AdmissionContext, Admitted, DeclInfo, Evidence, EvidenceError, RecordError,
    Rejection, Replay, ReplayError, SnapshotError, StaleDependency, admit, replay,
};
pub use arena::{ARENA_TYPE, ArenaView, DeclHeader, DeclKind, theorem_sentence};
pub use checker::{CheckInput, Checker, RunError, Verdict, corpus_runner, run_check};
pub use codec::{DecodeError, SchemaError, decode_canonical};
pub use epoch::{
    ActiveEpoch, CheckerEpoch, Conformance, EpochError, InstallRefusal, Refusal, validate_upgrade,
};
pub use link::{Link, LinkKind, NAMESPACE, raw_link, record_link};
pub use records::{
    AdmittedEntry, Alias, AliasesV1, Binder, BinderInfo, BlockKind, CertificateV1, CheckConfig,
    CheckReport, CheckV1, CheckerV1, ClaimV1, CorpusV1, Edge, Expect, ImportReceiptV1,
    ImportResolver, ImporterProfile, IssuerV1, JudgmentV1, LogicV1, ObjectFormat, Outcome,
    PolicyV1, Record, Shape, SnapshotV1, SourceRevision, StateV1, TheoryError, TheoryV1,
    TransitionV1, UpgradeV1, WitnessV1, value_shape,
};
#[cfg(any(test, feature = "test-issuer"))]
pub use sign::test_issuer;
pub use sign::{
    SignatureError, SigningKey, VerifyingKey, issuer_record, sign_judgment, sign_transition,
    verify_judgment, verify_transition,
};
pub use store::{Fault, GetError, PutError, Store};
pub use walk::{Budget, Problem, Walk, walk, walk_snapshot};

#[cfg(test)]
mod tests;

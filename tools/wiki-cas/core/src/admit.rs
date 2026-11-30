//! Admission: a policy decides whether a signed judgment admits its claim into a snapshot under
//! construction.
//!
//! [`admit`] is pure. It reads an [`Evidence`] bundle (the judgment and every record it binds,
//! checked by link) and an [`AdmissionContext`] (the snapshot under construction: its theories,
//! the claims admitted so far and the active checker epoch). It either returns an [`Admitted`]
//! handle, which nothing else can construct, or a typed [`Rejection`].
//!
//! [`Evidence`] is built only from records checked against the links that name them and from the
//! exact bytes of every arena the check read (its dependencies, the claim's sentence and the
//! witness's proof); what admission knows about a declaration ([`DeclInfo`]) is derived from its
//! bytes, never supplied alongside them. An [`AdmissionContext`] is under the logic its active
//! epoch's manifest declares, and only takes theories under that logic whose declarations are all
//! axioms and closed under imports ([`AdmissionContext::add_theory`]).
//!
//! Checks run in this order, so each rejection names the first failure:
//!
//! 1. the judgment's issuer is one of the policy's ([`Rejection::UnknownIssuer`]);
//! 2. its signature verifies ([`Rejection::BadSignature`]);
//! 3. the witness is for the check's claim ([`Rejection::ClaimWitnessMismatch`]);
//! 4. the claim's logic is the policy's ([`Rejection::LogicMismatch`]);
//! 5. the judgment's context is the claim's theory ([`Rejection::ContextMismatch`]);
//! 6. the check accepted ([`Rejection::NotAccepted`]);
//! 7. the check ran on the policy's checker epoch, which is the active one
//!    ([`Rejection::WrongEpoch`]), and that epoch's manifest declares the claim's logic
//!    ([`Rejection::EpochLogicMismatch`]);
//! 8. every axiom the check reports is permitted by both the policy and the check's
//!    configuration ([`Rejection::UnpermittedAxiom`]);
//! 9. every import of the sentence, the proof and each dependency is itself a dependency
//!    ([`Rejection::OpenDependencies`]), so the dependencies cover everything the proof can use,
//!    directly or through other declarations;
//! 10. the claim's theory is in the context ([`Rejection::TheoryNotInContext`]) under the claim's
//!     logic, and (if the policy requires fresh dependencies) every dependency is in that theory,
//!     or is a theorem whose lemma claim the check assumes and the context lists
//!     ([`Rejection::Stale`]);
//! 11. every axiom dependency is a declaration of the claim's exact theory at its recorded CID,
//!     whatever the freshness flag and whatever names the policy permits
//!     ([`Rejection::PrimitiveOutsideTheory`]): a same-named axiom of another theory version is a
//!     substitution, not a policy input;
//! 12. every lemma claim is already admitted in the context under the same logic and theory
//!     ([`Rejection::UnsatisfiedAssumption`]): the check's assumptions and, whatever the check
//!     assumes, whatever the theory lists and whatever the freshness flag, the claim of every
//!     theorem dependency. Since each lemma was itself admitted only with its own lemmas, every
//!     lemma used transitively is admitted;
//! 13. the theory lists none of the theorems used ([`Rejection::NonPrimitiveTheory`]).

use std::collections::{BTreeMap, BTreeSet};

use covalence_cas_trait::{Get, Put};

use covalence_lib_data::Bytes;

use crate::arena::{DeclKind, theorem_sentence};
use crate::codec::SchemaError;
use crate::epoch::CheckerEpoch;
use crate::link::{Link, record_link};
use crate::records::{
    AdmittedEntry, CheckV1, CheckerV1, ClaimV1, Expect, IssuerV1, JudgmentV1, LogicV1, Outcome,
    PolicyV1, Record, SnapshotV1, TheoryError, TheoryV1, WitnessV1,
};
use crate::sign::{SignatureError, verify_judgment};
use crate::store::{GetError, Store, arena_of};

/// What admission needs to know about a declaration a check used. Admission only sees values
/// [`Evidence`] derived from the declaration's own bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclInfo {
    /// Axiom or theorem.
    pub kind: DeclKind,
    /// Its Lean name.
    pub name: Vec<String>,
    /// For a theorem, the sentence it states (the arena without `decl`).
    pub sentence: Option<Link>,
    /// The declaration arenas it imports.
    pub imports: Vec<Link>,
}

impl DeclInfo {
    /// Read the declaration arena whose block is `bytes`, checking that `bytes` are the block
    /// `decl` names.
    pub fn of_bytes(decl: &Link, bytes: &[u8]) -> Result<DeclInfo, EvidenceError> {
        let actual = record_link(bytes);
        if actual != *decl {
            return Err(EvidenceError::Binding {
                field: "check.dependencies",
                expected: *decl,
                actual,
            });
        }
        let (value, view) = arena_of(decl, bytes, Expect::DeclArena)?;
        let header = view
            .decl
            .expect("a block admitted as a declaration arena has a header");
        let sentence = match header.kind {
            DeclKind::Theorem => Some(theorem_sentence(&value)?),
            DeclKind::Axiom => None,
        };
        Ok(DeclInfo {
            kind: header.kind,
            name: header.name,
            sentence,
            imports: view.imports,
        })
    }

    /// The name as `axiomsUsed` spells it (components joined by `.`).
    pub fn dotted(&self) -> String {
        self.name.join(".")
    }
}

/// Why an evidence bundle could not be assembled. These are not verdicts: the evidence is
/// missing or inconsistent, and nothing was admitted or rejected.
#[derive(Debug, thiserror::Error)]
pub enum EvidenceError {
    /// A linked record could not be read.
    #[error(transparent)]
    Get(#[from] GetError),
    /// A record is outside its schema.
    #[error(transparent)]
    Schema(#[from] SchemaError),
    /// A record is not the one its referrer links.
    #[error("{field} links {expected}, but the record supplied is {actual}")]
    Binding {
        /// The linking field, such as `judgment.check`.
        field: &'static str,
        /// The link in the referrer.
        expected: Link,
        /// The supplied record's link.
        actual: Link,
    },
    /// The arenas supplied are not exactly the check's dependencies, the claim's sentence and
    /// the witness's proof.
    #[error("arenas supplied do not match check.dependencies, claim.sentence and witness.proof")]
    Dependencies,
}

/// A judgment and every record it binds, each checked against the link that names it.
#[derive(Clone, Debug)]
pub struct Evidence {
    judgment_link: Link,
    judgment: JudgmentV1,
    issuer: IssuerV1,
    check: CheckV1,
    claim: ClaimV1,
    witness: WitnessV1,
    decls: BTreeMap<Link, DeclInfo>,
    roots: BTreeMap<Link, Vec<Link>>,
}

impl Evidence {
    /// Bind decoded records: the judgment's issuer and check, the check's claim and witness, and
    /// the exact bytes of the arenas the check read, keyed by link: every dependency's
    /// declaration arena, the claim's sentence and the witness's proof. Each block must hash to
    /// its key; what admission reads about it ([`DeclInfo`], imports) is derived from those
    /// bytes.
    pub fn new(
        judgment: JudgmentV1,
        issuer: IssuerV1,
        check: CheckV1,
        claim: ClaimV1,
        witness: WitnessV1,
        arenas: &BTreeMap<Link, Bytes>,
    ) -> Result<Evidence, EvidenceError> {
        let bind = |field, expected: Link, actual: Link| {
            if expected == actual {
                Ok(())
            } else {
                Err(EvidenceError::Binding {
                    field,
                    expected,
                    actual,
                })
            }
        };
        bind("judgment.issuer", judgment.issuer, issuer.cid()?)?;
        bind("judgment.check", judgment.check, check.cid()?)?;
        bind("check.claim", check.claim, claim.cid()?)?;
        bind("check.witness", check.witness, witness.cid()?)?;
        let mut keys = check.dependencies.clone();
        keys.extend([claim.sentence, witness.proof]);
        if !arenas.keys().eq(keys.iter()) {
            return Err(EvidenceError::Dependencies);
        }
        let mut decls = BTreeMap::new();
        for decl in &check.dependencies {
            decls.insert(*decl, DeclInfo::of_bytes(decl, &arenas[decl])?);
        }
        let mut roots = BTreeMap::new();
        for (field, root) in [
            ("claim.sentence", claim.sentence),
            ("witness.proof", witness.proof),
        ] {
            let actual = record_link(&arenas[&root]);
            bind(field, root, actual)?;
            let (_, view) = arena_of(&root, &arenas[&root], Expect::TermArena)?;
            roots.insert(root, view.imports);
        }
        Ok(Evidence {
            judgment_link: judgment.cid()?,
            judgment,
            issuer,
            check,
            claim,
            witness,
            decls,
            roots,
        })
    }

    /// Read a judgment and everything it binds from a store.
    pub fn load<C: Get + Put>(
        store: &Store<C>,
        judgment: &Link,
    ) -> Result<Evidence, EvidenceError> {
        let judgment = store.get::<JudgmentV1>(judgment)?;
        let issuer = store.get::<IssuerV1>(&judgment.issuer)?;
        let check = store.get::<CheckV1>(&judgment.check)?;
        let claim = store.get::<ClaimV1>(&check.claim)?;
        let witness = store.get::<WitnessV1>(&check.witness)?;
        let mut arenas = BTreeMap::new();
        for link in check
            .dependencies
            .iter()
            .chain([&claim.sentence, &witness.proof])
        {
            arenas.insert(*link, store.read(link)?);
        }
        Evidence::new(judgment, issuer, check, claim, witness, &arenas)
    }

    /// The judgment's link.
    pub fn judgment_link(&self) -> Link {
        self.judgment_link
    }

    /// The judgment.
    pub fn judgment(&self) -> &JudgmentV1 {
        &self.judgment
    }

    /// The issuer.
    pub fn issuer(&self) -> &IssuerV1 {
        &self.issuer
    }

    /// The check (its link is `judgment().check`).
    pub fn check(&self) -> &CheckV1 {
        &self.check
    }

    /// The claim (its link is `check().claim`).
    pub fn claim(&self) -> &ClaimV1 {
        &self.claim
    }

    /// The witness (its link is `check().witness`).
    pub fn witness(&self) -> &WitnessV1 {
        &self.witness
    }

    /// The check's dependencies.
    pub fn decls(&self) -> &BTreeMap<Link, DeclInfo> {
        &self.decls
    }
}

/// A dependency that is not current in the admission context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaleDependency {
    /// The declaration arena.
    pub decl: Link,
    /// Its Lean name.
    pub name: Vec<String>,
}

/// Why a policy does not admit a judgment.
#[derive(Debug, thiserror::Error)]
pub enum Rejection {
    /// The issuer is not one the policy trusts.
    #[error("issuer {issuer} is not in the policy")]
    UnknownIssuer {
        /// The judgment's issuer.
        issuer: Link,
    },
    /// The signature does not verify.
    #[error("bad signature from {issuer}")]
    BadSignature {
        /// The judgment's issuer.
        issuer: Link,
        /// Why.
        #[source]
        source: SignatureError,
    },
    /// The witness is for another claim than the check's.
    #[error("the check is for {check_claim}, its witness for {witness_claim}")]
    ClaimWitnessMismatch {
        /// `check.claim`.
        check_claim: Link,
        /// `witness.claim`.
        witness_claim: Link,
    },
    /// The claim (or its theory) is under another logic.
    #[error("logic {found} is not {expected}")]
    LogicMismatch {
        /// The required logic.
        expected: Link,
        /// The logic found.
        found: Link,
    },
    /// The judgment vouches in another theory than the claim's.
    #[error("judgment context {context} is not the claim's theory {theory}")]
    ContextMismatch {
        /// `judgment.context`.
        context: Link,
        /// `claim.theory`.
        theory: Link,
    },
    /// The check did not accept.
    #[error("the check's outcome is {outcome}")]
    NotAccepted {
        /// The outcome.
        outcome: Outcome,
        /// The checker's error, if any.
        error: Option<String>,
    },
    /// The active checker epoch is declared for another logic than the claim's.
    #[error("epoch {epoch} decides logic {epoch_logic}, not {logic}")]
    EpochLogicMismatch {
        /// The active epoch's manifest.
        epoch: Link,
        /// The logic its manifest declares (`checkerV1.theory`).
        epoch_logic: Link,
        /// The claim's (and policy's) logic.
        logic: Link,
    },
    /// The check ran on another checker epoch than the policy's active one.
    #[error("check ran on {check}; the policy requires {policy}, the active epoch is {active}")]
    WrongEpoch {
        /// `check.checker`.
        check: Link,
        /// `policy.checker`.
        policy: Link,
        /// The context's active epoch.
        active: Link,
    },
    /// The proof uses axioms the policy or the check's configuration does not permit.
    #[error("unpermitted axioms: {axioms:?}")]
    UnpermittedAxiom {
        /// The offending axioms.
        axioms: Vec<String>,
    },
    /// The claim's sentence, the witness's proof or a dependency imports a declaration that is
    /// not among the check's dependencies, so the check does not account for everything the
    /// proof can use.
    #[error("{decl} imports {import}, which is not a dependency")]
    OpenDependencies {
        /// The importing arena (sentence, proof or dependency).
        decl: Link,
        /// The import missing from `check.dependencies`.
        import: Link,
    },
    /// The claim's theory lists theorem declarations the check used. A theory's declarations
    /// are primitives; a theorem is used only through its admitted lemma claim.
    #[error("theory {theory} lists {} theorem declarations", theorems.len())]
    NonPrimitiveTheory {
        /// The claim's theory.
        theory: Link,
        /// The theorems it lists.
        theorems: Vec<StaleDependency>,
    },
    /// The check used axiom declarations that are not in the claim's theory at their recorded
    /// CIDs. This holds with or without fresh dependencies: a primitive is never a policy input.
    #[error("{} primitives are not in theory {theory}", primitives.len())]
    PrimitiveOutsideTheory {
        /// The claim's theory.
        theory: Link,
        /// The axiom declarations outside it.
        primitives: Vec<StaleDependency>,
    },
    /// The check used declarations that are not current in the context.
    #[error("stale evidence: {} dependencies are not in theory {theory}", dependencies.len())]
    Stale {
        /// The claim's theory.
        theory: Link,
        /// The missing or changed declarations.
        dependencies: Vec<StaleDependency>,
    },
    /// The claim's theory is not in the snapshot under construction.
    #[error("theory {theory} is not in the admission context")]
    TheoryNotInContext {
        /// The claim's theory.
        theory: Link,
    },
    /// Assumed lemma claims are not admitted in the context.
    #[error("unsatisfied assumptions: {claims:?}")]
    UnsatisfiedAssumption {
        /// The lemma claims not admitted.
        claims: Vec<Link>,
    },
}

/// Proof that a policy admitted a judgment in a context. Only [`admit`] constructs it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Admitted {
    entry: AdmittedEntry,
    policy: Link,
    epoch: Link,
    claim: ClaimV1,
    assumptions: BTreeSet<Link>,
}

impl Admitted {
    /// The admitted claim.
    pub fn claim(&self) -> Link {
        self.entry.claim
    }

    /// Its witness.
    pub fn witness(&self) -> Link {
        self.entry.witness
    }

    /// The accepted check.
    pub fn check(&self) -> Link {
        self.entry.check
    }

    /// The judgment admitted.
    pub fn judgment(&self) -> Link {
        self.entry.judgment
    }

    /// The policy that admitted it.
    pub fn policy(&self) -> Link {
        self.policy
    }

    /// The snapshot entry.
    pub fn entry(&self) -> AdmittedEntry {
        self.entry
    }
}

/// Decide whether `policy` admits `evidence` into `context`. Pure; see the [module](self) docs
/// for the order of checks.
pub fn admit(
    policy: &PolicyV1,
    evidence: &Evidence,
    context: &AdmissionContext,
) -> Result<Admitted, Rejection> {
    let judgment = &evidence.judgment;
    let check = &evidence.check;
    let claim = &evidence.claim;
    if !policy.issuers.contains(&judgment.issuer) {
        return Err(Rejection::UnknownIssuer {
            issuer: judgment.issuer,
        });
    }
    verify_judgment(&evidence.issuer, judgment).map_err(|source| Rejection::BadSignature {
        issuer: judgment.issuer,
        source,
    })?;
    if evidence.witness.claim != check.claim {
        return Err(Rejection::ClaimWitnessMismatch {
            check_claim: check.claim,
            witness_claim: evidence.witness.claim,
        });
    }
    if claim.logic != policy.logic {
        return Err(Rejection::LogicMismatch {
            expected: policy.logic,
            found: claim.logic,
        });
    }
    if judgment.context != claim.theory {
        return Err(Rejection::ContextMismatch {
            context: judgment.context,
            theory: claim.theory,
        });
    }
    if check.outcome != Outcome::Accepted {
        return Err(Rejection::NotAccepted {
            outcome: check.outcome,
            error: check.report.error.clone(),
        });
    }
    if check.checker != policy.checker || check.checker != context.epoch {
        return Err(Rejection::WrongEpoch {
            check: check.checker,
            policy: policy.checker,
            active: context.epoch,
        });
    }
    if context.logic != claim.logic {
        return Err(Rejection::EpochLogicMismatch {
            epoch: context.epoch,
            epoch_logic: context.logic,
            logic: claim.logic,
        });
    }
    let permitted = |axiom: &String| {
        policy.permitted_axioms.contains(axiom) && check.config.permitted_axioms.contains(axiom)
    };
    let axioms: Vec<String> = check
        .report
        .axioms_used
        .iter()
        .filter(|axiom| !permitted(axiom))
        .cloned()
        .collect();
    if !axioms.is_empty() {
        return Err(Rejection::UnpermittedAxiom { axioms });
    }
    let imports = evidence.roots.iter().chain(
        evidence
            .decls
            .iter()
            .map(|(decl, info)| (decl, &info.imports)),
    );
    for (decl, imports) in imports {
        if let Some(import) = imports
            .iter()
            .find(|import| !check.dependencies.contains(*import))
        {
            return Err(Rejection::OpenDependencies {
                decl: *decl,
                import: *import,
            });
        }
    }
    let listing = |current: &dyn Fn(&Link, &DeclInfo) -> bool| -> Vec<StaleDependency> {
        evidence
            .decls
            .iter()
            .filter(|(decl, info)| !current(decl, info))
            .map(|(decl, info)| StaleDependency {
                decl: *decl,
                name: info.name.clone(),
            })
            .collect()
    };
    let Some(theory) = context.theories.get(&claim.theory) else {
        if policy.require_fresh_dependencies {
            let dependencies = listing(&|decl, _| {
                context
                    .theories
                    .values()
                    .any(|theory| theory.decls.contains(decl))
            });
            if !dependencies.is_empty() {
                return Err(Rejection::Stale {
                    theory: claim.theory,
                    dependencies,
                });
            }
        }
        return Err(Rejection::TheoryNotInContext {
            theory: claim.theory,
        });
    };
    if theory.logic != claim.logic {
        return Err(Rejection::LogicMismatch {
            expected: claim.logic,
            found: theory.logic,
        });
    }
    if policy.require_fresh_dependencies {
        let dependencies = listing(&|decl, _| {
            theory.decls.contains(decl) || assumes_listed_lemma(evidence, context, decl)
        });
        if !dependencies.is_empty() {
            return Err(Rejection::Stale {
                theory: claim.theory,
                dependencies,
            });
        }
    }
    // Every primitive the check used must be the theory's own declaration at its recorded CID,
    // whatever `require_fresh_dependencies` says. An axiom from outside the claim's exact theory,
    // such as a same-named axiom of another theory version, is a substitution; permitting its
    // name in the policy and the check's configuration does not admit it.
    let primitives =
        listing(&|decl, info| info.kind != DeclKind::Axiom || theory.decls.contains(decl));
    if !primitives.is_empty() {
        return Err(Rejection::PrimitiveOutsideTheory {
            theory: claim.theory,
            primitives,
        });
    }
    // Every theorem the check used, listed in the theory or not and fresh or not, is assumed:
    // its lemma claim must be admitted here. Lemmas of lemmas follow, since each lemma was
    // admitted only once its own lemmas were.
    let mut assumptions = check.assumptions.clone();
    for info in evidence.decls.values() {
        if let Some(sentence) = info.sentence {
            let lemma = ClaimV1 {
                logic: claim.logic,
                theory: claim.theory,
                sentence,
            };
            assumptions.insert(lemma.cid().expect("a claim of links encodes"));
        }
    }
    let claims: Vec<Link> = assumptions
        .iter()
        .filter(|lemma| {
            context.admitted.get(*lemma).is_none_or(|admitted| {
                admitted.logic != claim.logic || admitted.theory != claim.theory
            })
        })
        .copied()
        .collect();
    if !claims.is_empty() {
        return Err(Rejection::UnsatisfiedAssumption { claims });
    }
    let theorems =
        listing(&|decl, info| info.kind != DeclKind::Theorem || !theory.decls.contains(decl));
    if !theorems.is_empty() {
        return Err(Rejection::NonPrimitiveTheory {
            theory: claim.theory,
            theorems,
        });
    }
    Ok(Admitted {
        entry: AdmittedEntry {
            claim: check.claim,
            witness: check.witness,
            check: judgment.check,
            judgment: evidence.judgment_link,
        },
        policy: policy.cid().expect("a decoded policy encodes"),
        epoch: context.epoch,
        claim: claim.clone(),
        assumptions,
    })
}

/// Whether `decl` is a theorem whose claim, in the evidence claim's logic and theory, the check
/// assumes and the context lists (admitted or not).
fn assumes_listed_lemma(evidence: &Evidence, context: &AdmissionContext, decl: &Link) -> bool {
    let Some(sentence) = evidence.decls.get(decl).and_then(|info| info.sentence) else {
        return false;
    };
    let lemma = ClaimV1 {
        logic: evidence.claim.logic,
        theory: evidence.claim.theory,
        sentence,
    };
    lemma.cid().is_ok_and(|lemma| {
        evidence.check.assumptions.contains(&lemma)
            && (context.claims.contains(&lemma) || context.admitted.contains_key(&lemma))
    })
}

/// Why an [`Admitted`] handle cannot be recorded in a context.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum RecordError {
    /// It was admitted under another active epoch.
    #[error("admitted under epoch {admitted}, the context's is {context}")]
    Epoch {
        /// The handle's epoch.
        admitted: Link,
        /// The context's.
        context: Link,
    },
    /// It was admitted under another policy than earlier admissions.
    #[error("admitted under policy {admitted}, earlier admissions under {context}")]
    Policy {
        /// The handle's policy.
        admitted: Link,
        /// The context's.
        context: Link,
    },
    /// Its theory is not in this context.
    #[error("theory {theory} is not in this context")]
    Theory {
        /// The claim's theory.
        theory: Link,
    },
    /// An assumption is not admitted in this context.
    #[error("assumption {claim} is not admitted in this context")]
    Assumption {
        /// The lemma claim.
        claim: Link,
    },
}

/// Why a snapshot cannot be built from a context.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum SnapshotError {
    /// The context's admissions were made under another policy.
    #[error("admissions were made under policy {admitted}, not {snapshot}")]
    Policy {
        /// The policy the snapshot names.
        snapshot: Link,
        /// The policy admissions were made under.
        admitted: Link,
    },
}

/// Why a theory cannot enter an admission context.
#[derive(Debug, thiserror::Error)]
pub enum AddTheoryError {
    /// The theory, its logic or a declaration could not be read (including a declaration that
    /// is not a declaration arena).
    #[error(transparent)]
    Get(#[from] GetError),
    /// The theory is under another logic than the context's epoch decides.
    #[error("theory logic {found} is not the epoch's {expected}")]
    Logic {
        /// The logic the active epoch's manifest declares.
        expected: Link,
        /// The theory's.
        found: Link,
    },
    /// The theory lists a theorem; its declarations must be primitives (axioms).
    #[error("theory lists the theorem {decl} ({})", name.join("."))]
    Theorem {
        /// The theorem's declaration arena.
        decl: Link,
        /// Its Lean name.
        name: Vec<String>,
    },
    /// A declaration imports one outside the theory.
    #[error(transparent)]
    NotClosed(#[from] TheoryError<GetError>),
}

/// The snapshot under construction: its theories, active checker epoch, the claims admitted so
/// far, and the other records it will list (claims, witnesses, checks and judgments, admitted or
/// not, so failed checks stay inspectable).
#[derive(Clone, Debug)]
pub struct AdmissionContext {
    epoch: Link,
    logic: Link,
    policy: Option<Link>,
    theories: BTreeMap<Link, TheoryV1>,
    admitted: BTreeMap<Link, ClaimV1>,
    entries: BTreeSet<AdmittedEntry>,
    claims: BTreeSet<Link>,
    witnesses: BTreeSet<Link>,
    checks: BTreeSet<Link>,
    judgments: BTreeSet<Link>,
}

impl AdmissionContext {
    /// An empty context under the active checker epoch `epoch` (see
    /// [`ActiveEpoch::current`](crate::epoch::ActiveEpoch::current)). Its claims must be under the
    /// logic the epoch's manifest declares.
    pub fn new(epoch: &CheckerEpoch) -> AdmissionContext {
        AdmissionContext::under(epoch.manifest(), epoch.checker())
    }

    fn under(epoch: Link, checker: &CheckerV1) -> AdmissionContext {
        AdmissionContext {
            epoch,
            logic: checker.theory,
            policy: None,
            theories: BTreeMap::new(),
            admitted: BTreeMap::new(),
            entries: BTreeSet::new(),
            claims: BTreeSet::new(),
            witnesses: BTreeSet::new(),
            checks: BTreeSet::new(),
            judgments: BTreeSet::new(),
        }
    }

    /// The active checker epoch.
    pub fn epoch(&self) -> Link {
        self.epoch
    }

    /// The logic the active epoch decides.
    pub fn logic(&self) -> Link {
        self.logic
    }

    /// Add the theory at `theory`, read from `store`; returns its link. The theory must be
    /// under the epoch's logic (which must resolve), list only axiom declarations, and be
    /// closed under imports. On error the context is unchanged.
    pub fn add_theory<C: Get + Put>(
        &mut self,
        store: &Store<C>,
        theory: &Link,
    ) -> Result<Link, AddTheoryError> {
        let record = store.get::<TheoryV1>(theory)?;
        if record.logic != self.logic {
            return Err(AddTheoryError::Logic {
                expected: self.logic,
                found: record.logic,
            });
        }
        store.get::<LogicV1>(&record.logic)?;
        for decl in &record.decls {
            let (_, view) = store.get_arena(decl, Expect::DeclArena)?;
            let header = view
                .decl
                .expect("a block admitted as a declaration arena has a header");
            if header.kind != DeclKind::Axiom {
                return Err(AddTheoryError::Theorem {
                    decl: *decl,
                    name: header.name,
                });
            }
        }
        record.closed(store)?;
        self.theories.insert(*theory, record);
        Ok(*theory)
    }

    /// Add a theory without reading its declarations, for tests of admission's own checks.
    #[cfg(test)]
    pub(crate) fn add_theory_unchecked(&mut self, theory: TheoryV1) -> Link {
        let link = theory.cid().unwrap();
        self.theories.insert(link, theory);
        link
    }

    /// The theories.
    pub fn theories(&self) -> &BTreeMap<Link, TheoryV1> {
        &self.theories
    }

    /// Whether `claim` is admitted.
    pub fn is_admitted(&self, claim: &Link) -> bool {
        self.admitted.contains_key(claim)
    }

    /// The admissions so far.
    pub fn entries(&self) -> &BTreeSet<AdmittedEntry> {
        &self.entries
    }

    /// List a claim without admitting it.
    pub fn add_claim(&mut self, claim: Link) {
        self.claims.insert(claim);
    }

    /// List a witness without admitting it.
    pub fn add_witness(&mut self, witness: Link) {
        self.witnesses.insert(witness);
    }

    /// List a check (for example a rejected one) without admitting it.
    pub fn add_check(&mut self, check: Link) {
        self.checks.insert(check);
    }

    /// List a judgment without admitting it.
    pub fn add_judgment(&mut self, judgment: Link) {
        self.judgments.insert(judgment);
    }

    /// Record an admission made in this context.
    pub fn record(&mut self, admitted: Admitted) -> Result<(), RecordError> {
        if admitted.epoch != self.epoch {
            return Err(RecordError::Epoch {
                admitted: admitted.epoch,
                context: self.epoch,
            });
        }
        if let Some(policy) = self.policy.filter(|policy| *policy != admitted.policy) {
            return Err(RecordError::Policy {
                admitted: admitted.policy,
                context: policy,
            });
        }
        if !self.theories.contains_key(&admitted.claim.theory) {
            return Err(RecordError::Theory {
                theory: admitted.claim.theory,
            });
        }
        if let Some(claim) = admitted
            .assumptions
            .iter()
            .find(|claim| !self.admitted.contains_key(*claim))
        {
            return Err(RecordError::Assumption { claim: *claim });
        }
        let entry = admitted.entry;
        self.policy = Some(admitted.policy);
        self.admitted.insert(entry.claim, admitted.claim);
        self.entries.insert(entry);
        self.claims.insert(entry.claim);
        self.witnesses.insert(entry.witness);
        self.checks.insert(entry.check);
        self.judgments.insert(entry.judgment);
        Ok(())
    }

    /// The snapshot record: this context's theories, listed records, admissions and epoch, under
    /// `policy`, built from the import `source`, succeeding `previous`.
    pub fn snapshot(
        &self,
        source: Link,
        policy: Link,
        previous: Option<Link>,
    ) -> Result<SnapshotV1, SnapshotError> {
        if let Some(admitted) = self.policy.filter(|admitted| *admitted != policy) {
            return Err(SnapshotError::Policy {
                snapshot: policy,
                admitted,
            });
        }
        Ok(SnapshotV1 {
            source,
            theories: self.theories.keys().copied().collect(),
            claims: self.claims.clone(),
            witnesses: self.witnesses.clone(),
            checks: self.checks.clone(),
            judgments: self.judgments.clone(),
            admitted: self.entries.clone(),
            epoch: self.epoch,
            policy,
            previous,
        })
    }
}

/// The result of re-admitting a snapshot's admissions under a consumer's policy.
#[derive(Debug)]
pub struct Replay {
    /// The snapshot.
    pub snapshot: SnapshotV1,
    /// A context holding the snapshot's theories and every admission that replayed.
    pub context: AdmissionContext,
    /// Admissions the policy rejects, with the first reason (assumptions that never became
    /// admitted report [`Rejection::UnsatisfiedAssumption`]).
    pub rejected: Vec<(AdmittedEntry, Rejection)>,
}

/// Why a snapshot could not be replayed (as opposed to an admission being rejected).
#[derive(Debug, thiserror::Error)]
pub enum ReplayError {
    /// A record could not be read.
    #[error(transparent)]
    Get(#[from] GetError),
    /// Evidence could not be assembled.
    #[error(transparent)]
    Evidence(#[from] EvidenceError),
    /// A snapshot theory cannot enter the context.
    #[error(transparent)]
    Theory(#[from] AddTheoryError),
    /// An admitted entry's parts are not what its judgment binds.
    #[error("admitted entry for {claim} does not match its judgment")]
    Entry {
        /// The entry's claim.
        claim: Link,
    },
}

/// Re-admit every admission of the snapshot at `snapshot` under `policy` (the consumer's own,
/// which need not be the one the snapshot names), lemmas before the claims that assume them.
/// This is what a verifier runs to check a published snapshot's admitted claims.
pub fn replay<C: Get + Put>(
    store: &Store<C>,
    snapshot: &Link,
    policy: &PolicyV1,
) -> Result<Replay, ReplayError> {
    let snapshot = store.get::<SnapshotV1>(snapshot)?;
    let checker = store.get::<CheckerV1>(&snapshot.epoch)?;
    let mut context = AdmissionContext::under(snapshot.epoch, &checker);
    for theory in &snapshot.theories {
        context.add_theory(store, theory)?;
    }
    context.claims.extend(snapshot.claims.iter().copied());
    context.witnesses.extend(snapshot.witnesses.iter().copied());
    context.checks.extend(snapshot.checks.iter().copied());
    context.judgments.extend(snapshot.judgments.iter().copied());
    let mut pending = Vec::new();
    for entry in &snapshot.admitted {
        let evidence = Evidence::load(store, &entry.judgment)?;
        let bound = AdmittedEntry {
            claim: evidence.check.claim,
            witness: evidence.check.witness,
            check: evidence.judgment.check,
            judgment: entry.judgment,
        };
        if bound != *entry {
            return Err(ReplayError::Entry { claim: entry.claim });
        }
        pending.push((*entry, evidence));
    }
    let mut rejected = Vec::new();
    loop {
        let mut progress = false;
        let mut waiting = Vec::new();
        for (entry, evidence) in pending {
            match admit(policy, &evidence, &context) {
                Ok(admitted) => {
                    context
                        .record(admitted)
                        .expect("an admission made in this context records in it");
                    progress = true;
                }
                Err(rejection @ Rejection::UnsatisfiedAssumption { .. }) => {
                    waiting.push((entry, evidence, rejection));
                }
                Err(rejection) => rejected.push((entry, rejection)),
            }
        }
        if !progress || waiting.is_empty() {
            rejected.extend(
                waiting
                    .into_iter()
                    .map(|(entry, _, rejection)| (entry, rejection)),
            );
            break;
        }
        pending = waiting
            .into_iter()
            .map(|(entry, evidence, _)| (entry, evidence))
            .collect();
    }
    Ok(Replay {
        snapshot,
        context,
        rejected,
    })
}

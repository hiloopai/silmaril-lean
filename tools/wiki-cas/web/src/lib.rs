//! Browser verification of published P10 wiki snapshots.
//!
//! A page fetches blocks from an untrusted server and pins its trust anchors: snapshot and
//! policy CIDs, the issuer CID and the checker upgrades it examines. [`Session::verify`] takes
//! the anchors and every fetched block (a [bundle](#bundle)) and reports, as JSON:
//! - every block read through wiki-core's checked [`Store::read`]: bytes that do not hash to the
//!   CID they were fetched as are a typed `corrupt` failure, a linked block nobody supplied a
//!   typed `missing` one (in the walk);
//! - a typed walk of each snapshot's closure ([`walk_snapshot`]);
//! - [`replay`] of each snapshot under its pinned policy, and why each judgment the snapshot
//!   holds but did not admit is refused ([`admit`] in the replayed context);
//! - for each check record in each snapshot, the exact checkRequestV1 the checker seam builds
//!   (the closure of the theory's declarations, the sentence and the proof through arena
//!   imports) and the checker code CID its epoch manifest names;
//! - for each pinned upgrade, the same request for every witness the snapshots record as
//!   rejected, under the upgrade's current and candidate epochs.
//!
//! The page runs each request with the named checker module and hands the response to
//! [`Session::compare`], which rebuilds the check record with [`run_check`]: a re-execution
//! agrees only if it reproduces the signed check's exact CID.
//!
//! # Bundle
//!
//! `u32 little-endian header length ‖ header ‖ block bytes in header order`; the header is JSON
//! `{"anchors": {"roots": [{"label", "snapshot", "policy"}...], "issuer", "upgrades": [cid...]},
//! "blocks": [[cid, length]...]}`.
#![deny(unsafe_code)]

#[cfg(target_arch = "wasm32")]
mod abi;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::error::Error;
use std::fmt;

use covalence_cas_trait::{Error as CasError, Get, Put};
use covalence_lib_cid::{Cid, Fact};
use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;
use data_encoding::{BASE64, HEXLOWER};
use serde_json::{Map, Value as Json, json};
use wiki_arena::Arena;
use wiki_arena::request::{CheckRequest, CheckResponse, Outcome as Wire};
use wiki_core::{
    AdmittedEntry, AliasesV1, Budget, CertificateV1, CheckConfig, CheckInput, CheckV1, Checker,
    CheckerEpoch, ClaimV1, EpochError, Evidence, EvidenceError, Expect, Fault, GetError,
    ImportReceiptV1, IssuerV1, JudgmentV1, Link, LinkKind, Outcome, PolicyV1, Rejection,
    ReplayError, RunError, SnapshotV1, Store, TheoryV1, TransitionV1, UpgradeV1, Verdict, Walk,
    WitnessV1, admit, decode_canonical, raw_link, replay, run_check, verify_judgment,
    verify_transition, walk_snapshot,
};

/// Far above any wiki snapshot, so a walk that stops short has a real problem.
const BUDGET: Budget = Budget {
    max_blocks: 100_000,
    max_bytes: 1 << 30,
};

/// The blocks a page supplied, each under the CID it was fetched as, returned unchecked:
/// [`Store`] reads check them, so this type never vouches for bytes.
#[derive(Default)]
pub struct Blocks(RefCell<BTreeMap<Cid, Bytes>>);

impl fmt::Debug for Blocks {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Blocks")
            .field(&self.0.borrow().len())
            .finish()
    }
}

impl Get for Blocks {
    fn get_unchecked(&self, key: &Cid) -> Result<Option<Bytes>, CasError> {
        Ok(self.0.borrow().get(key).cloned())
    }
}

/// Puts hold the check records rebuilt from re-executions; they never replace a supplied block.
impl Put for Blocks {
    fn put(&self, bytes: Bytes) -> Result<Cid, CasError> {
        let key = Cid::from(raw_link(&bytes));
        self.0.borrow_mut().entry(key).or_insert(bytes);
        Ok(key)
    }

    fn put_fact(&self, fact: Fact) -> Result<Cid, CasError> {
        let key = *fact.claim();
        self.0
            .borrow_mut()
            .entry(key)
            .or_insert_with(|| fact.bytes().clone());
        Ok(key)
    }
}

/// One pinned snapshot and the policy a consumer replays it under.
#[derive(Clone, Debug)]
struct Root {
    label: String,
    snapshot: Link,
    policy: Link,
}

#[derive(Clone, Debug)]
struct Anchors {
    roots: Vec<Root>,
    issuer: Link,
    upgrades: Vec<Link>,
    transitions: Vec<Link>,
}

fn anchor_link(value: &Json, what: &str) -> Result<Link, String> {
    let text = value
        .as_str()
        .ok_or_else(|| format!("{what} is not a string"))?;
    text.parse::<Link>()
        .map_err(|error| format!("{what} {text:?} is not a CID: {error}"))
}

fn parse(bundle: &[u8]) -> Result<(Anchors, Vec<(String, Bytes)>), String> {
    let (len, rest) = bundle
        .split_first_chunk::<4>()
        .ok_or("the bundle is shorter than its header length")?;
    let len = u32::from_le_bytes(*len) as usize;
    if rest.len() < len {
        return Err("the header runs past the end of the bundle".into());
    }
    let (header, mut body) = rest.split_at(len);
    let header: Json =
        serde_json::from_slice(header).map_err(|error| format!("header: {error}"))?;
    let anchors = &header["anchors"];
    let roots = anchors["roots"]
        .as_array()
        .ok_or("anchors.roots is not a list")?
        .iter()
        .map(|root| {
            Ok(Root {
                label: root["label"]
                    .as_str()
                    .ok_or("a root has no label")?
                    .to_owned(),
                snapshot: anchor_link(&root["snapshot"], "a root's snapshot")?,
                policy: anchor_link(&root["policy"], "a root's policy")?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let issuer = anchor_link(&anchors["issuer"], "anchors.issuer")?;
    let upgrades = match anchors["upgrades"].as_array() {
        Some(items) => items
            .iter()
            .map(|item| anchor_link(item, "an upgrade"))
            .collect::<Result<Vec<_>, String>>()?,
        None => Vec::new(),
    };
    let transitions = match anchors["transitions"].as_array() {
        Some(items) => items
            .iter()
            .map(|item| anchor_link(item, "a transition decision"))
            .collect::<Result<Vec<_>, String>>()?,
        None => Vec::new(),
    };
    let mut blocks = Vec::new();
    for entry in header["blocks"].as_array().ok_or("blocks is not a list")? {
        let name = entry[0].as_str().ok_or("a block has no CID")?;
        let size = entry[1]
            .as_u64()
            .and_then(|size| usize::try_from(size).ok())
            .ok_or_else(|| format!("block {name} has no length"))?;
        if body.len() < size {
            return Err(format!("block {name} runs past the end of the bundle"));
        }
        let (bytes, tail) = body.split_at(size);
        blocks.push((name.to_owned(), Bytes::copy_from_slice(bytes)));
        body = tail;
    }
    if !body.is_empty() {
        return Err(format!("{} bytes follow the last block", body.len()));
    }
    Ok((
        Anchors {
            roots,
            issuer,
            upgrades,
            transitions,
        },
        blocks,
    ))
}

fn fault_token(fault: Fault) -> &'static str {
    match fault {
        Fault::Missing => "missing",
        Fault::Corrupt => "corrupt",
        Fault::Unavailable => "unavailable",
        Fault::Malformed => "malformed",
        Fault::WrongType => "wrongType",
    }
}

fn rejection_token(rejection: &Rejection) -> &'static str {
    match rejection {
        Rejection::UnknownIssuer { .. } => "unknownIssuer",
        Rejection::BadSignature { .. } => "badSignature",
        Rejection::ClaimWitnessMismatch { .. } => "claimWitnessMismatch",
        Rejection::LogicMismatch { .. } => "logicMismatch",
        Rejection::ContextMismatch { .. } => "contextMismatch",
        Rejection::NotAccepted { .. } => "notAccepted",
        Rejection::WrongEpoch { .. } => "wrongEpoch",
        Rejection::UnpermittedAxiom { .. } => "unpermittedAxiom",
        Rejection::Stale { .. } => "stale",
        Rejection::TheoryNotInContext { .. } => "theoryNotInContext",
        Rejection::UnsatisfiedAssumption { .. } => "unsatisfiedAssumption",
        Rejection::EpochLogicMismatch { .. } => "epochLogicMismatch",
        Rejection::OpenDependencies { .. } => "openDependencies",
        Rejection::NonPrimitiveTheory { .. } => "nonPrimitiveTheory",
        Rejection::PrimitiveOutsideTheory { .. } => "primitiveOutsideTheory",
    }
}

/// The read failure under `error`, through wiki-core's transparent wrappers.
fn read_failure<'e>(error: &'e (dyn Error + 'static)) -> Option<&'e GetError> {
    let mut next = Some(error);
    while let Some(error) = next {
        let found = error
            .downcast_ref::<GetError>()
            .or_else(|| match error.downcast_ref::<ReplayError>()? {
                ReplayError::Get(inner) | ReplayError::Evidence(EvidenceError::Get(inner)) => {
                    Some(inner)
                }
                _ => None,
            })
            .or_else(|| match error.downcast_ref::<EvidenceError>()? {
                EvidenceError::Get(inner) => Some(inner),
                _ => None,
            })
            .or_else(|| match error.downcast_ref::<EpochError>()? {
                EpochError::Get(inner) => Some(inner),
                _ => None,
            })
            .or_else(|| match error.downcast_ref::<RunError<Infallible>>()? {
                RunError::Get(inner) => Some(inner),
                _ => None,
            });
        if found.is_some() {
            return found;
        }
        next = error.source();
    }
    None
}

/// `error` and its causes, outermost first (a wrapper that only repeats its cause is skipped).
fn chain(error: &(dyn Error + 'static)) -> String {
    let mut last = error.to_string();
    let mut display = last.clone();
    let mut source = error.source();
    while let Some(cause) = source {
        let next = cause.to_string();
        if next != last {
            display = format!("{display}: {next}");
        }
        last = next;
        source = cause.source();
    }
    display
}

/// A typed failure: its kind, the block and fault when a read failed, and the error chain.
fn failure(kind: &str, error: &(dyn Error + 'static)) -> Json {
    let read = read_failure(error);
    json!({
        "kind": kind,
        "fault": read.map(|error| fault_token(error.fault())),
        "link": read.map(|error| error.link().to_string()),
        "display": chain(error),
    })
}

fn plain_failure(kind: &str, display: impl Into<String>) -> Json {
    json!({"kind": kind, "display": display.into()})
}

fn links<'a>(links: impl IntoIterator<Item = &'a Link>) -> Json {
    Json::from_iter(links.into_iter().map(ToString::to_string))
}

/// One block a page fetched as `cid`, authenticated before discovery follows anything in it.
///
/// `authentic` is true only when the bytes hash to `cid` under a supported profile (the checked
/// [`Store::read`]); otherwise `error` is the typed read failure and `links` is empty, so a page
/// never follows edges out of bytes it has not authenticated. The links of an authentic canonical
/// DRISL block are its CIDs; a raw block has none. Authentic links are still only names to fetch:
/// [`Session::verify`] checks whatever is fetched.
pub fn block_links(cid: &str, bytes: &[u8]) -> Json {
    let link = match cid.parse::<Link>() {
        Ok(link) => link,
        Err(error) => {
            return json!({"cid": cid, "authentic": false, "links": [], "error": {"kind": "block",
                "fault": "badCid", "link": cid, "display": format!("{cid:?} is not a CID: {error}")}});
        }
    };
    let store = Store::new(Blocks::default());
    store
        .cas()
        .0
        .borrow_mut()
        .insert(Cid::from(link), Bytes::copy_from_slice(bytes));
    if let Err(error) = store.read(&link) {
        return json!({"cid": cid, "authentic": false, "links": [], "error": failure("block", &error)});
    }
    if !LinkKind::Record.admits(&link) {
        return json!({"cid": cid, "authentic": true, "links": []});
    }
    match decode_canonical(bytes) {
        Ok(value) => {
            let mut found = BTreeSet::new();
            let mut pending = vec![&value];
            while let Some(next) = pending.pop() {
                match next {
                    Value::Link(link) => {
                        found.insert(link.to_string());
                    }
                    Value::List(items) => pending.extend(items),
                    Value::Map(entries) => pending.extend(entries.values()),
                    _ => {}
                }
            }
            json!({"cid": cid, "authentic": true, "links": found})
        }
        Err(error) => json!({"cid": cid, "authentic": true, "links": [],
            "error": {"kind": "block", "fault": "malformed", "link": cid, "display": error.to_string()}}),
    }
}

/// Source names for claims and witnesses, from a snapshot's import receipt.
#[derive(Debug, Default)]
struct Names {
    by_witness: BTreeMap<Link, String>,
    by_claim: BTreeMap<Link, Vec<String>>,
}

impl Names {
    fn load(store: &Store<Blocks>, source: &Link) -> Option<Names> {
        let receipt = store.get::<ImportReceiptV1>(source).ok()?;
        let aliases = store.get::<AliasesV1>(&receipt.aliases).ok()?;
        let mut names = Names::default();
        for (name, alias) in &aliases.entries {
            let name = name.join(".");
            if let Some(witness) = alias.witness {
                names.by_witness.insert(witness, name.clone());
            }
            if let Some(claim) = alias.claim {
                names.by_claim.entry(claim).or_default().push(name);
            }
        }
        Some(names)
    }

    /// The source name of a witness, else of its claim (a witness no source declares).
    fn alias(&self, claim: &Link, witness: &Link) -> Option<(String, &'static str)> {
        if let Some(name) = self.by_witness.get(witness) {
            return Some((name.clone(), "witness"));
        }
        self.by_claim
            .get(claim)
            .map(|names| (names.join(" = "), "claim"))
    }
}

/// The namespace of a theory's first declaration, such as `Wiki.Order`.
fn theory_name(store: &Store<Blocks>, theory: &TheoryV1) -> Option<String> {
    let decl = theory.decls.iter().next()?;
    let (_, view) = store.get_arena(decl, Expect::DeclArena).ok()?;
    let name = view.decl?.name;
    Some(name[..name.len().saturating_sub(1)].join("."))
}

/// The checkRequestV1 the checker seam sends for `witness` (as wiki-cli's `WasmChecker`): every
/// arena reachable from the theory's declarations, the sentence and the proof through imports.
fn request_bytes(
    store: &Store<Blocks>,
    theory: &TheoryV1,
    claim: &ClaimV1,
    witness: &WitnessV1,
    permitted: &BTreeSet<String>,
) -> Result<Vec<u8>, Json> {
    let mut blocks = BTreeMap::new();
    let mut stack: Vec<Link> = theory
        .decls
        .iter()
        .copied()
        .chain([claim.sentence, witness.proof])
        .collect();
    while let Some(link) = stack.pop() {
        if blocks.contains_key(&link) {
            continue;
        }
        let bytes = store
            .read(&link)
            .map_err(|error| failure("arena", &error))?;
        let arena = Arena::decode(&bytes).map_err(|error| {
            let mut failure = failure("arena", &error);
            failure["link"] = json!(link.to_string());
            failure
        })?;
        stack.extend(arena.imports().iter().copied());
        blocks.insert(link, bytes);
    }
    CheckRequest::new(
        blocks.into_values(),
        theory.decls.iter().copied(),
        claim.sentence,
        witness.proof,
        permitted.iter().cloned(),
        None,
    )
    .encode()
    .map_err(|error| failure("request", &error))
}

/// Fill `out` with what a request runs, as far as the records allow, and build its bytes.
fn build(
    store: &Store<Blocks>,
    run: &Run,
    names: Option<&Names>,
    out: &mut Map<String, Json>,
) -> Result<(Link, Vec<u8>), Json> {
    let witness = store
        .get::<WitnessV1>(&run.witness)
        .map_err(|error| failure("witness", &error))?;
    out.insert("claim".into(), json!(witness.claim.to_string()));
    if let Some((alias, by)) = names.and_then(|names| names.alias(&witness.claim, &run.witness)) {
        out.insert("alias".into(), json!(alias));
        out.insert("aliasBy".into(), json!(by));
    }
    let claim = store
        .get::<ClaimV1>(&witness.claim)
        .map_err(|error| failure("claim", &error))?;
    out.insert("sentence".into(), json!(claim.sentence.to_string()));
    out.insert("theory".into(), json!(claim.theory.to_string()));
    let theory = store
        .get::<TheoryV1>(&claim.theory)
        .map_err(|error| failure("theory", &error))?;
    if let Some(name) = theory_name(store, &theory) {
        out.insert("theoryName".into(), json!(name));
    }
    let epoch = CheckerEpoch::load(store, &run.epoch).map_err(|error| failure("epoch", &error))?;
    let code = epoch.checker().code;
    out.insert("epochVersion".into(), json!(epoch.state().version));
    out.insert("code".into(), json!(code.to_string()));
    let request = request_bytes(
        store,
        &theory,
        &claim,
        &witness,
        &run.config.permitted_axioms,
    )?;
    Ok((code, request))
}

/// What a request runs, and what its response must reproduce.
#[derive(Clone, Debug)]
struct Run {
    witness: Link,
    epoch: Link,
    config: CheckConfig,
    /// The recorded check a re-execution must rebuild, with its outcome.
    check: Option<(Link, Outcome)>,
    /// The judgment that makes `check` a *signed* check: one the snapshot lists for exactly this
    /// record, by the pinned issuer that the root's policy trusts, in the claim's theory, whose
    /// signature verifies under that issuer's key ([`signature`]). `None`: the check is unsigned,
    /// and no re-execution of it is reported as a signed match.
    judgment: Option<Link>,
}

/// Find the judgment that signs `check` among the snapshot's `judgments`: it must name exactly
/// `check`, be issued by the pinned `issuer` (the trust root, whose record pins the public key),
/// which `policy` must trust, vouch in the check's claim's theory, and carry an Ed25519 signature
/// that verifies under that issuer's key. `Err` lists why each candidate was refused.
fn signature(
    store: &Store<Blocks>,
    check: &Link,
    judgments: &BTreeMap<Link, Vec<(Link, JudgmentV1)>>,
    policy: &PolicyV1,
    issuer: &Link,
) -> Result<Link, String> {
    let candidates = judgments.get(check).map(Vec::as_slice).unwrap_or_default();
    if candidates.is_empty() {
        return Err(format!("the snapshot lists no judgment for check {check}"));
    }
    if !policy.issuers.contains(issuer) {
        return Err(format!(
            "the policy does not trust the pinned issuer {issuer}"
        ));
    }
    let claim = store
        .get::<CheckV1>(check)
        .map_err(|error| format!("check {check}: {}", chain(&error)))?
        .claim;
    let theory = store
        .get::<ClaimV1>(&claim)
        .map_err(|error| format!("claim {claim}: {}", chain(&error)))?
        .theory;
    let record = store
        .get::<IssuerV1>(issuer)
        .map_err(|error| format!("issuer {issuer}: {}", chain(&error)))?;
    let mut refused = Vec::new();
    for (link, judgment) in candidates {
        let reason = if judgment.issuer != *issuer {
            format!(
                "issued by {}, not the pinned issuer {issuer}",
                judgment.issuer
            )
        } else if judgment.context != theory {
            format!(
                "vouches in {}, not the claim's theory {theory}",
                judgment.context
            )
        } else {
            match verify_judgment(&record, judgment) {
                Ok(()) => return Ok(*link),
                Err(error) => format!("signature: {}", chain(&error)),
            }
        };
        refused.push(format!("judgment {link} {reason}"));
    }
    Err(refused.join("; "))
}

struct Builder<'s> {
    store: &'s Store<Blocks>,
    verified: BTreeSet<Link>,
    failures: Vec<Json>,
    requests: Vec<Json>,
    runs: Vec<Option<Run>>,
    by_check: BTreeMap<Link, usize>,
}

impl Builder<'_> {
    fn fail(&mut self, failure: Json) -> Json {
        self.failures.push(failure.clone());
        failure
    }

    /// Authenticate every supplied block: each is read back through [`Store::read`], which
    /// hashes it against the CID it was supplied as.
    fn blocks(&mut self, supplied: Vec<(String, Bytes)>) -> Json {
        let count = supplied.len();
        let bytes: usize = supplied.iter().map(|(_, bytes)| bytes.len()).sum();
        let mut failures = Vec::new();
        let mut list = Vec::new();
        for (name, bytes) in supplied {
            let size = bytes.len();
            let status = match name.parse::<Link>() {
                Err(error) => {
                    failures.push(json!({"kind": "block", "link": name, "fault": "badCid",
                        "display": format!("{name:?} is not a CID: {error}")}));
                    "badCid"
                }
                Ok(link) if self.store.cas().0.borrow().contains_key(&Cid::from(link)) => {
                    failures.push(json!({"kind": "block", "link": name, "fault": "duplicate",
                        "display": format!("{name} was supplied twice")}));
                    "duplicate"
                }
                Ok(link) => {
                    self.store
                        .cas()
                        .0
                        .borrow_mut()
                        .insert(Cid::from(link), bytes);
                    match self.store.read(&link) {
                        Ok(_) => {
                            self.verified.insert(link);
                            "verified"
                        }
                        Err(error) => {
                            failures.push(failure("block", &error));
                            fault_token(error.fault())
                        }
                    }
                }
            };
            list.push(json!({"cid": name, "bytes": size, "status": status}));
        }
        self.failures.extend(failures.iter().cloned());
        json!({"supplied": count, "bytes": bytes, "verified": self.verified.len(),
            "failures": failures, "list": list})
    }

    fn issuer(&mut self, link: &Link) -> Json {
        match self.store.get::<IssuerV1>(link) {
            Ok(issuer) => json!({"cid": link.to_string(), "name": issuer.name,
                "publicKey": HEXLOWER.encode(&issuer.public_key)}),
            Err(error) => {
                let failure = self.fail(failure("issuer", &error));
                json!({"cid": link.to_string(), "error": failure})
            }
        }
    }

    fn entry(&mut self, entry: &AdmittedEntry, names: Option<&Names>, issuer: &Link) -> Json {
        let mut out = json!({"claim": entry.claim.to_string(), "witness": entry.witness.to_string(),
            "check": entry.check.to_string(), "judgment": entry.judgment.to_string()});
        if let Some((alias, _)) = names.and_then(|names| names.alias(&entry.claim, &entry.witness))
        {
            out["alias"] = json!(alias);
        }
        match self.store.get::<JudgmentV1>(&entry.judgment) {
            Ok(judgment) if judgment.issuer == *issuer => {}
            Ok(judgment) => {
                out["error"] = self.fail(plain_failure(
                    "anchor",
                    format!(
                        "{} is signed by {}, not the pinned issuer {issuer}",
                        entry.judgment, judgment.issuer
                    ),
                ));
            }
            Err(error) => out["error"] = self.fail(failure("judgment", &error)),
        }
        out
    }

    fn root(&mut self, root: &Root, issuer: &Link) -> Json {
        let mut out = json!({"label": root.label, "snapshot": root.snapshot.to_string(),
            "policy": root.policy.to_string()});
        let walk = walk_snapshot(self.store, root.snapshot, BUDGET);
        out["walk"] = walk_json(&walk);
        for problem in &walk.problems {
            let mut failure = failure("walk", &problem.error);
            failure["root"] = json!(root.label);
            failure["parent"] = json!(problem.parent.map(|link| link.to_string()));
            self.fail(failure);
        }
        if !walk.frontier.is_empty() {
            self.fail(plain_failure(
                "walk",
                format!(
                    "{}: {} links were left unvisited",
                    root.label,
                    walk.frontier.len()
                ),
            ));
        }
        let policy = match self.store.get::<PolicyV1>(&root.policy) {
            Ok(policy) => policy,
            Err(error) => {
                out["policyRecord"] = json!({"error": self.fail(failure("policy", &error))});
                return out;
            }
        };
        out["policyRecord"] = json!({"logic": policy.logic.to_string(), "issuers": links(&policy.issuers),
            "checker": policy.checker.to_string(), "permittedAxioms": policy.permitted_axioms,
            "requireFreshDependencies": policy.require_fresh_dependencies});
        if !policy.issuers.contains(issuer) {
            self.fail(plain_failure(
                "anchor",
                format!(
                    "policy {} does not admit the pinned issuer {issuer}",
                    root.policy
                ),
            ));
        }
        let snapshot = match self.store.get::<SnapshotV1>(&root.snapshot) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                out["snapshotRecord"] = json!({"error": self.fail(failure("snapshot", &error))});
                return out;
            }
        };
        out["snapshotRecord"] = json!({"source": snapshot.source.to_string(),
            "epoch": snapshot.epoch.to_string(), "policy": snapshot.policy.to_string(),
            "previous": snapshot.previous.map(|link| link.to_string()),
            "theories": snapshot.theories.len(), "claims": snapshot.claims.len(),
            "witnesses": snapshot.witnesses.len(), "checks": snapshot.checks.len(),
            "judgments": snapshot.judgments.len(), "admitted": snapshot.admitted.len()});
        let names = Names::load(self.store, &snapshot.source);
        let mut admitted_checks = BTreeSet::new();
        let mut reasons: BTreeMap<Link, Vec<Json>> = BTreeMap::new();
        let replayed = match replay(self.store, &root.snapshot, &policy) {
            Ok(replayed) => Some(replayed),
            Err(error) => {
                out["replay"] = json!({"ok": false, "error": self.fail(failure("replay", &error))});
                None
            }
        };
        if let Some(replayed) = &replayed {
            let entries = replayed.context.entries();
            let admitted: Vec<Json> = entries
                .iter()
                .map(|entry| {
                    admitted_checks.insert(entry.check);
                    self.entry(entry, names.as_ref(), issuer)
                })
                .collect();
            let rejected: Vec<Json> = replayed
                .rejected
                .iter()
                .map(|(entry, rejection)| {
                    let mut out = self.entry(entry, names.as_ref(), issuer);
                    out["reason"] = json!(rejection_token(rejection));
                    out["display"] = json!(rejection.to_string());
                    out
                })
                .collect();
            if !rejected.is_empty() {
                self.fail(plain_failure(
                    "replay",
                    format!(
                        "{}: {} admissions do not replay under {}",
                        root.label,
                        rejected.len(),
                        root.policy
                    ),
                ));
            }
            let admitted_judgments: BTreeSet<Link> =
                entries.iter().map(|entry| entry.judgment).collect();
            let mut not_admitted = Vec::new();
            for judgment in snapshot
                .judgments
                .iter()
                .filter(|link| !admitted_judgments.contains(link))
            {
                let item = match Evidence::load(self.store, judgment) {
                    Ok(evidence) => {
                        let check = evidence.judgment().check;
                        let (reason, display) = match admit(&policy, &evidence, &replayed.context) {
                            Ok(_) => (
                                "admissible",
                                "the policy admits it, but the snapshot does not list it"
                                    .to_owned(),
                            ),
                            Err(rejection) => (rejection_token(&rejection), rejection.to_string()),
                        };
                        let mut item = json!({"judgment": judgment.to_string(), "check": check.to_string(),
                            "claim": evidence.check().claim.to_string(),
                            "witness": evidence.check().witness.to_string(),
                            "reason": reason, "display": display});
                        if let Some((alias, _)) = names.as_ref().and_then(|names| {
                            names.alias(&evidence.check().claim, &evidence.check().witness)
                        }) {
                            item["alias"] = json!(alias);
                        }
                        reasons.entry(check).or_default().push(item.clone());
                        item
                    }
                    Err(error) => json!({"judgment": judgment.to_string(),
                        "error": self.fail(failure("evidence", &error))}),
                };
                not_admitted.push(item);
            }
            out["replay"] = json!({"ok": rejected.is_empty(), "admitted": admitted,
                "rejected": rejected, "notAdmitted": not_admitted});
        }
        // Judgments by the check they name; only these can make a check a signed one.
        let mut judgments: BTreeMap<Link, Vec<(Link, JudgmentV1)>> = BTreeMap::new();
        for link in &snapshot.judgments {
            if let Ok(judgment) = self.store.get::<JudgmentV1>(link) {
                judgments
                    .entry(judgment.check)
                    .or_default()
                    .push((*link, judgment));
            }
        }
        let checks: Vec<Json> = snapshot
            .checks
            .iter()
            .map(|check| {
                let signed = signature(self.store, check, &judgments, &policy, issuer);
                let index = self.signed_request(check, names.as_ref(), &root.label, signed);
                let admission = if admitted_checks.contains(check) {
                    json!({"result": "admitted"})
                } else if let Some(reasons) = reasons.get(check) {
                    json!({"result": "rejected", "reasons": reasons})
                } else if replayed.is_none() {
                    json!({"result": "replayFailed"})
                } else {
                    json!({"result": "notJudged"})
                };
                json!({"request": index, "admission": admission})
            })
            .collect();
        out["checks"] = json!(checks);
        out
    }

    /// Describe and build a request for `run` into `request`, then register both.
    fn push(&mut self, mut request: Json, run: Option<Run>, names: Option<&Names>) -> usize {
        let index = self.requests.len();
        request["index"] = json!(index);
        request["runnable"] = json!(false);
        if let Some(run) = &run {
            request["witness"] = json!(run.witness.to_string());
            request["epoch"] = json!(run.epoch.to_string());
            request["fuel"] = json!(run.config.fuel);
            request["permittedAxioms"] = json!(run.config.permitted_axioms);
            let out = request.as_object_mut().expect("a request is a JSON object");
            match build(self.store, run, names, out) {
                Ok((code, bytes)) => {
                    let size = self
                        .store
                        .cas()
                        .0
                        .borrow()
                        .get(&Cid::from(code))
                        .map(Bytes::len);
                    request["codeBytes"] = json!(size);
                    request["request"] = json!(BASE64.encode(&bytes));
                    request["requestBytes"] = json!(bytes.len());
                    if self.verified.contains(&code) {
                        request["runnable"] = json!(true);
                    } else {
                        request["error"] = self.fail(plain_failure(
                            "code",
                            format!("checker module {code} is not among the verified blocks"),
                        ));
                    }
                }
                Err(failure) => request["error"] = self.fail(failure),
            }
        }
        self.requests.push(request);
        self.runs.push(run);
        index
    }

    /// The request that re-executes snapshot check `link`. It is `signed` only when `signed`
    /// holds a verified judgment for the record (under some root that lists it); otherwise it is
    /// `unsigned`, a typed `signature` failure, and [`Session::compare`] never reports it as a
    /// signed match.
    fn signed_request(
        &mut self,
        link: &Link,
        names: Option<&Names>,
        label: &str,
        signed: Result<Link, String>,
    ) -> usize {
        let signature = match &signed {
            Ok(judgment) => json!({"root": label, "judgment": judgment.to_string()}),
            Err(reason) => json!({"root": label, "error": reason}),
        };
        if let Some(&index) = self.by_check.get(link) {
            if let Some(roots) = self.requests[index]["roots"].as_array_mut() {
                roots.push(json!(label));
            }
            if let Some(list) = self.requests[index]["signatures"].as_array_mut() {
                list.push(signature);
            }
            match signed {
                Ok(judgment) => {
                    if let Some(run) = self.runs[index]
                        .as_mut()
                        .filter(|run| run.judgment.is_none())
                    {
                        run.judgment = Some(judgment);
                        self.requests[index]["kind"] = json!("signed");
                        self.requests[index]["judgment"] = json!(judgment.to_string());
                    }
                }
                Err(reason) => self.unsigned(link, label, reason),
            }
            return index;
        }
        let judgment = match signed {
            Ok(judgment) => Some(judgment),
            Err(reason) => {
                self.unsigned(link, label, reason);
                None
            }
        };
        let mut request = json!({"kind": if judgment.is_some() { "signed" } else { "unsigned" },
            "roots": [label], "check": link.to_string(), "signatures": [signature],
            "judgment": judgment.map(|link| link.to_string())});
        let run = match self.store.get::<CheckV1>(link) {
            Ok(check) => {
                request["signedOutcome"] = json!(check.outcome.as_str());
                request["signedError"] = json!(check.report.error);
                request["signedAxioms"] = json!(check.report.axioms_used);
                request["signedDependencies"] = links(&check.dependencies);
                request["assumptions"] = links(&check.assumptions);
                Some(Run {
                    witness: check.witness,
                    epoch: check.checker,
                    config: check.config.clone(),
                    check: Some((*link, check.outcome)),
                    judgment,
                })
            }
            Err(error) => {
                request["error"] = self.fail(failure("check", &error));
                None
            }
        };
        let index = self.push(request, run, names);
        self.by_check.insert(*link, index);
        index
    }

    fn unsigned(&mut self, check: &Link, label: &str, reason: String) {
        self.fail(plain_failure(
            "signature",
            format!("{label}: check {check} carries no verified judgment: {reason}"),
        ));
    }

    /// A pinned checker transition decision: `authorized` only if it is a well-formed
    /// `transitionV1` whose signature verifies under the issuer record it names, the policy it was
    /// decided under trusts that issuer and governs its `before` epoch, its successor policy
    /// governs `after` under the same logic, both policies are pinned root policies, it binds the
    /// upgrade (before, after), a certificate for that upgrade and the candidate epoch's corpus,
    /// and its outcome is `accepted`. The conformance run itself (both epochs on the corpus) is
    /// not repeated here; it is executable evidence on a pinned corpus, not a soundness proof.
    fn transition(&mut self, link: &Link, roots: &[Root]) -> Json {
        let mut out = json!({"decision": link.to_string(), "authorized": false});
        let decision = match self.store.get::<TransitionV1>(link) {
            Ok(decision) => decision,
            Err(error) => {
                out["error"] = self.fail(failure("transition", &error));
                return out;
            }
        };
        for (key, value) in [
            ("issuer", decision.issuer),
            ("policy", decision.policy),
            ("before", decision.before),
            ("after", decision.after),
            ("upgrade", decision.upgrade),
            ("certificate", decision.certificate),
            ("corpus", decision.corpus),
            ("successorPolicy", decision.successor_policy),
        ] {
            out[key] = json!(value.to_string());
        }
        out["generation"] = json!(decision.generation);
        out["outcome"] = json!(decision.outcome.as_str());
        let governs = |policy: &Link| -> Vec<&str> {
            roots
                .iter()
                .filter(|root| root.policy == *policy)
                .map(|root| root.label.as_str())
                .collect()
        };
        out["policyRoots"] = json!(governs(&decision.policy));
        out["successorRoots"] = json!(governs(&decision.successor_policy));
        let checked = (|| -> Result<(), Json> {
            let get = |kind: &str, error: GetError| failure(kind, &error);
            let issuer = self
                .store
                .get::<IssuerV1>(&decision.issuer)
                .map_err(|error| get("transition", error))?;
            verify_transition(&issuer, &decision)
                .map_err(|error| failure("transitionSignature", &error))?;
            let policy = self
                .store
                .get::<PolicyV1>(&decision.policy)
                .map_err(|error| get("transition", error))?;
            let successor = self
                .store
                .get::<PolicyV1>(&decision.successor_policy)
                .map_err(|error| get("transition", error))?;
            let upgrade = self
                .store
                .get::<UpgradeV1>(&decision.upgrade)
                .map_err(|error| get("transition", error))?;
            let certificate = self
                .store
                .get::<CertificateV1>(&decision.certificate)
                .map_err(|error| get("transition", error))?;
            let after = CheckerEpoch::load(self.store, &decision.after)
                .map_err(|error| failure("transition", &error))?;
            let binding = |what: &str| plain_failure("transitionBinding", what.to_owned());
            if !policy.issuers.contains(&decision.issuer) {
                return Err(binding("the decision's policy does not trust its issuer"));
            }
            if governs(&decision.policy).is_empty()
                || governs(&decision.successor_policy).is_empty()
            {
                return Err(binding(
                    "the decision's policies are not pinned root policies",
                ));
            }
            for (what, expected, actual) in [
                (
                    "policy.checker is not decision.before",
                    policy.checker,
                    decision.before,
                ),
                (
                    "successorPolicy.checker is not decision.after",
                    successor.checker,
                    decision.after,
                ),
                (
                    "successorPolicy.logic is not the policy's logic",
                    successor.logic,
                    policy.logic,
                ),
                (
                    "successorPolicy.logic is not the successor's logic",
                    successor.logic,
                    after.checker().theory,
                ),
                (
                    "upgrade.before is not decision.before",
                    upgrade.before,
                    decision.before,
                ),
                (
                    "upgrade.after is not decision.after",
                    upgrade.after,
                    decision.after,
                ),
                (
                    "certificate.upgrade is not decision.upgrade",
                    certificate.upgrade,
                    decision.upgrade,
                ),
                (
                    "the successor's corpus is not decision.corpus",
                    after.state().corpus,
                    decision.corpus,
                ),
            ] {
                if expected != actual {
                    return Err(binding(what));
                }
            }
            if decision.outcome != Outcome::Accepted {
                return Err(plain_failure(
                    "transitionDeclined",
                    "the decision rejects the transition",
                ));
            }
            Ok(())
        })();
        match checked {
            Ok(()) => out["authorized"] = json!(true),
            Err(failure) => out["error"] = self.fail(failure),
        }
        out
    }

    fn upgrade(&mut self, link: &Link) -> Json {
        let mut out = json!({"upgrade": link.to_string()});
        let loaded = self
            .store
            .get::<UpgradeV1>(link)
            .map_err(|error| failure("upgrade", &error))
            .and_then(|upgrade| {
                let load = |manifest| {
                    CheckerEpoch::load(self.store, manifest)
                        .map_err(|error| failure("epoch", &error))
                };
                Ok((load(&upgrade.before)?, load(&upgrade.after)?, upgrade))
            });
        let (current, candidate, upgrade) = match loaded {
            Ok(loaded) => loaded,
            Err(failure) => {
                out["error"] = self.fail(failure);
                return out;
            }
        };
        out["before"] = json!(upgrade.before.to_string());
        out["after"] = json!(upgrade.after.to_string());
        out["currentCode"] = json!(current.checker().code.to_string());
        out["candidateCode"] = json!(candidate.checker().code.to_string());
        // The witnesses the snapshots record as rejected, under the corpus configuration the
        // upgrade's validation runs with.
        let rejected: Vec<(usize, Link)> = self
            .runs
            .iter()
            .enumerate()
            .filter_map(|(index, run)| match run {
                Some(Run {
                    witness,
                    check: Some((_, Outcome::Rejected)),
                    ..
                }) => Some((index, *witness)),
                _ => None,
            })
            .collect();
        let config = current.corpus().config.clone();
        let mut cases = Vec::new();
        for (recorded, witness) in rejected {
            let mut sides = Vec::new();
            for (role, epoch) in [("current", upgrade.before), ("candidate", upgrade.after)] {
                let mut request = json!({"kind": "upgrade", "role": role, "upgrade": link.to_string(), "roots": []});
                for field in ["alias", "aliasBy"] {
                    request[field] = self.requests[recorded][field].clone();
                }
                let run = Run {
                    witness,
                    epoch,
                    config: config.clone(),
                    check: None,
                    judgment: None,
                };
                sides.push(self.push(request, Some(run), None));
            }
            cases.push(json!({"witness": witness.to_string(), "recorded": recorded,
                "recordedSigned": self.runs[recorded].as_ref().is_some_and(|run| run.judgment.is_some()),
                "inCorpus": current.corpus().witnesses.contains(&witness),
                "current": sides[0], "candidate": sides[1]}));
        }
        out["cases"] = json!(cases);
        out
    }
}

fn walk_json(walk: &Walk) -> Json {
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for kind in walk.blocks.values() {
        *kinds.entry(kind.token()).or_default() += 1;
    }
    let problems: Vec<Json> = walk
        .problems
        .iter()
        .map(|problem| {
            json!({"link": problem.error.link().to_string(),
                "parent": problem.parent.map(|link| link.to_string()),
                "fault": fault_token(problem.error.fault()), "display": chain(&problem.error)})
        })
        .collect();
    json!({"complete": walk.is_complete(), "blocks": walk.blocks.len(), "bytes": walk.bytes,
        "kinds": kinds, "external": links(&walk.external), "problems": problems,
        "frontier": links(walk.frontier.iter().map(|edge| &edge.link))})
}

/// A checker that answers with a verdict already computed (by the page's re-execution).
#[derive(Debug)]
struct Replayed(Verdict);

impl Checker for Replayed {
    type Error = Infallible;

    fn check(&self, _: &CheckInput<'_>) -> Result<Verdict, Infallible> {
        Ok(self.0.clone())
    }
}

/// A verified bundle, kept so that re-executions can be compared with the checks they rerun.
#[derive(Debug)]
pub struct Session {
    store: Store<Blocks>,
    runs: Vec<Option<Run>>,
}

impl Session {
    /// Verify a [bundle](crate#bundle). The report is JSON; `verified` is true only when every
    /// block authenticates, every walk is complete, every replay admits what its snapshot lists,
    /// the anchors hold and every request could be built.
    pub fn verify(bundle: &[u8]) -> (Option<Session>, Json) {
        let (anchors, supplied) = match parse(bundle) {
            Ok(parsed) => parsed,
            Err(reason) => {
                let failure = plain_failure("bundle", reason);
                return (None, json!({"verified": false, "failures": [failure]}));
            }
        };
        let store = Store::new(Blocks::default());
        let (report, runs) = {
            let mut builder = Builder {
                store: &store,
                verified: BTreeSet::new(),
                failures: Vec::new(),
                requests: Vec::new(),
                runs: Vec::new(),
                by_check: BTreeMap::new(),
            };
            let blocks = builder.blocks(supplied);
            let issuer = builder.issuer(&anchors.issuer);
            let roots: Vec<Json> = anchors
                .roots
                .iter()
                .map(|root| builder.root(root, &anchors.issuer))
                .collect();
            let upgrades: Vec<Json> = anchors
                .upgrades
                .iter()
                .map(|link| builder.upgrade(link))
                .collect();
            let transitions: Vec<Json> = anchors
                .transitions
                .iter()
                .map(|link| builder.transition(link, &anchors.roots))
                .collect();
            let anchors = json!({
                "roots": anchors.roots.iter().map(|root| json!({"label": root.label,
                    "snapshot": root.snapshot.to_string(), "policy": root.policy.to_string()}))
                    .collect::<Vec<_>>(),
                "issuer": anchors.issuer.to_string(),
                "upgrades": links(&anchors.upgrades),
                "transitions": links(&anchors.transitions),
            });
            let report = json!({"anchors": anchors, "verified": builder.failures.is_empty(),
                "failures": builder.failures, "blocks": blocks, "issuer": issuer, "roots": roots,
                "requests": builder.requests, "upgrades": upgrades, "transitions": transitions});
            (report, builder.runs)
        };
        (Some(Session { store, runs }), report)
    }

    /// Compare the checkResponseV1 a page got for request `index` (through `wiki_panic` after a
    /// trap if `via_panic`) with what it re-executes: rebuild the check record from the
    /// response with [`run_check`]. `agrees` is true only when the rebuilt record is the recorded
    /// one, byte for byte, *and* a verified judgment by the pinned issuer signs that record (see
    /// [`Run::judgment`]); a replay of an unsigned check is `unsigned`, never a signed match.
    /// `agrees` is null for upgrade runs, which re-execute no recorded check. A response that
    /// is not [`CheckResponse::is_exact`] is a `resolution` failure, never a verdict.
    pub fn compare(&self, index: usize, via_panic: bool, response: &[u8]) -> Json {
        let failed = |failure: Json| json!({"index": index, "agrees": false, "error": failure});
        let Some(Some(run)) = self.runs.get(index) else {
            return failed(plain_failure(
                "index",
                format!("no runnable request {index}"),
            ));
        };
        let decoded = match CheckResponse::decode(response) {
            Ok(decoded) => decoded,
            Err(error) => return failed(failure("response", &error)),
        };
        // Only an exact-input response is evidence about the signed check: a diagnostic by-name
        // response is about a different, name-resolved input, so it neither rebuilds a signed
        // record nor counts toward an upgrade (wiki-host refuses it the same way).
        if !decoded.is_exact() {
            return failed(plain_failure(
                "resolution",
                format!(
                    "the response is {:?}, not an exact-input response: not evidence for the signed check",
                    decoded.resolution
                ),
            ));
        }
        let (outcome, error) = match decoded.outcome {
            Wire::Accepted => (Outcome::Accepted, None),
            Wire::Rejected { error } => (Outcome::Rejected, Some(error)),
            Wire::Unresolved { missing } => {
                return failed(plain_failure(
                    "unresolved",
                    format!(
                        "the checker lacks blocks {:?}: not a verdict",
                        missing.iter().map(ToString::to_string).collect::<Vec<_>>()
                    ),
                ));
            }
        };
        // wiki-host's rule: a response read after a trap must be a kernel rejection.
        if via_panic
            && !error
                .as_deref()
                .is_some_and(|error| error.starts_with("kernel: "))
        {
            return failed(plain_failure(
                "response",
                "wiki_panic returned something other than a kernel rejection",
            ));
        }
        let verdict = Verdict {
            outcome,
            error: error.clone(),
            axioms_used: decoded.axioms_used.iter().cloned().collect(),
            dependencies: decoded.dependencies.iter().copied().collect(),
        };
        let rebuilt = CheckerEpoch::load(&self.store, &run.epoch)
            .map_err(|error| failure("epoch", &error))
            .and_then(|epoch| {
                run_check(
                    &self.store,
                    &Replayed(verdict),
                    &epoch,
                    &run.witness,
                    &run.config,
                )
                .map_err(|error| failure("rebuild", &error))
            });
        let rebuilt = match rebuilt {
            Ok((link, _)) => link,
            Err(failure) => return failed(failure),
        };
        json!({
            "index": index,
            "outcome": outcome.as_str(),
            "rejection": error,
            "viaPanic": via_panic,
            "axiomsUsed": decoded.axioms_used,
            "dependencies": links(&decoded.dependencies),
            "kernel": decoded.kernel,
            "rebuiltCheck": rebuilt.to_string(),
            // The recorded check this run rebuilds, whether or not anyone signed it.
            "recorded": run.check.map(|(check, recorded)| json!({"check": check.to_string(),
                "outcome": recorded.as_str(), "outcomeAgrees": recorded == outcome,
                "checkAgrees": check == rebuilt})),
            // Present only when a verified judgment by the pinned issuer signs that exact record.
            "signed": run.check.zip(run.judgment).map(|((check, signed), judgment)| json!({
                "check": check.to_string(), "judgment": judgment.to_string(),
                "outcome": signed.as_str(), "outcomeAgrees": signed == outcome,
                "checkAgrees": check == rebuilt})),
            // An exact replay that rebuilds a check nobody verifiably signed: never a signed match.
            "unsigned": run.check.is_some() && run.judgment.is_none(),
            "agrees": run.check.map(|(check, recorded)| {
                run.judgment.is_some() && recorded == outcome && check == rebuilt
            }),
        })
    }
}

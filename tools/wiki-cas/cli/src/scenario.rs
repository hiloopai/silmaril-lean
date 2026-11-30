//! The P10 acceptance scenario, end to end on one in-memory store:
//!
//! 1. Build the fixture Git repository (two pinned commits) and import each commit through the
//!    P08 importer under its exact Git IDs; check the source out of the store, build it with the
//!    pinned Lean toolchain and export its declarations. The export must equal the checked-in one.
//! 2. Turn each export into canonical arenas and wiki records: logic, theories, claims (logic,
//!    theory, sentence), witnesses, source aliases and an import receipt.
//! 3. Install checker epoch 1 (the content-addressed wasm checker) and check every witness, plus
//!    one deliberately mismatched witness, recording accepted and rejected checks. Checks resolve
//!    imports by exact CID: a proof that needs a declaration outside the theory (the v1 R_swap
//!    proof offered for the v2 claim) gets no verdict; its kernel rejection is shown only by a
//!    diagnostic by-name recheck, which is never admissible evidence.
//! 4. Sign judgments with the TEST issuer and admit them into snapshot v1 and snapshot v2.
//!    Evidence whose dependencies changed between the versions is refused as stale.
//! 5. Validate a successor checker against epoch 1 (conformance evidence) and install it only
//!    through a signed transition decision under epoch 1's policy; show that a rejecting decision,
//!    an issuer the policy does not trust and a replayed decision each leave the epoch unchanged.
//!    Refuse a malicious successor, then recheck under the successor and build the snapshot that is
//!    published after the upgrade.
//! 6. Run the storage-lifetime fixture (two checker jobs sharing an import) on real blocks.
//! 7. Write every block the evidence needs to `out/blocks/` and the evidence to `out/evidence.json`.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
};

use anyhow::{Context, Result, bail, ensure};
use covalence_cas_memory::MemoryCas;
use covalence_cas_trait::Cas;
use covalence_cas_vfs::{Path as FsPath, Profile, Tree};
use covalence_git_object::to_hex;
use covalence_lib_cid::Codec;
use serde_json::{Value as Json, json};
use wiki_arena::{
    Arena,
    leanexport::{Export, TheoremImport},
    ndjson::write_ndjson,
    request::{CheckRequest, Outcome as WireOutcome},
};
use wiki_core::{
    ActiveEpoch, AdmissionContext, AliasesV1, CertificateV1, CheckConfig, CheckV1, CheckerEpoch,
    CheckerV1, ClaimV1, CorpusV1, Edge, Evidence, Expect, ImportReceiptV1, ImporterProfile, Link,
    LogicV1, ObjectFormat, Outcome, PolicyV1, Record, Refusal, SigningKey, SnapshotV1,
    SourceRevision, StateV1, Store, TheoryV1, TransitionV1, UpgradeV1, WitnessV1, admit,
    corpus_runner, issuer_record, replay, run_check, sign_judgment, sign_transition, test_issuer,
    validate_upgrade, walk,
};
use wiki_store::{Backend, fixture::SharedImport};

use crate::{blocks, checker::WasmChecker, lean, source};

/// Where the scenario reads and writes.
#[derive(Debug, Clone)]
pub struct Inputs {
    /// tools/wiki-cas/fixture (sources, build-repo.sh, exports, expected.json).
    pub fixture: PathBuf,
    /// A scratch directory that must not exist yet.
    pub work: PathBuf,
    /// The output directory (blocks/ and evidence.json); must not exist yet.
    pub out: PathBuf,
    /// The three checker modules built by checker/build-wasm.sh.
    pub wasm_v1: PathBuf,
    /// Legitimate successor.
    pub wasm_successor: PathBuf,
    /// Accepts everything.
    pub wasm_malicious: PathBuf,
    /// The pinned toolchain's bin directory.
    pub lean_bin: PathBuf,
}

const MODULES: [&str; 2] = ["Wiki.Order", "Wiki.Relation"];
const FUEL: u64 = 50_000_000;

// The checker manifest's non-code fields are raw documents, so each epoch names exactly what it
// was certified against.
const ABI: &str = "wiki-checker ABI v1: wasm32 module with no imports exporting memory, \
wiki_alloc(i32)->i32, wiki_free(i32,i32), wiki_check(i32,i32)->i64 (out_ptr<<32|out_len) and \
wiki_panic()->i64; request inc.compsci.covalence.wiki.checkRequestV1, response checkResponseV1 \
(canonical DRISL). A trap with a recorded kernel panic is a rejection; any other trap or fuel \
exhaustion is no verdict.";
const SEMANTICS: &str = "Execution contract: wasmi 1.1.0 interpreter, eager compilation, fuel \
metering, memory capped at 1 GiB, no host imports, no clock, no randomness; the response is a \
deterministic function of the request bytes. Kernel: Lean 4 type theory as checked by nanoda_lib \
0.4.32 (vendored, parse_export_file public) without Nat/String extensions.";
const SCHEMA: &str = "Record schema: inc.compsci.covalence.wiki.* V1 (logicV1, theoryV1, \
arenaV1, claimV1, witnessV1, checkV1, checkerV1, stateV1, corpusV1, issuerV1, judgmentV1, \
policyV1, upgradeV1, certificateV1, snapshotV1, importReceiptV1, aliasesV1) as implemented by \
wiki-core and wiki-arena.";

/// One imported fixture version.
#[derive(Debug)]
struct Version {
    theories: BTreeMap<String, (Link, TheoryV1)>,
    /// Theorem name -> (claim, witness).
    theorems: BTreeMap<String, (Link, Link)>,
    imports: BTreeMap<String, TheoremImport>,
    receipt: Link,
}

fn json_list(value: &Json) -> Result<Vec<String>> {
    value
        .as_array()
        .context("expected a list")?
        .iter()
        .map(|item| item.as_str().map(str::to_owned).context("expected strings"))
        .collect()
}

fn put_arena<C: covalence_cas_trait::Get + covalence_cas_trait::Put>(
    store: &Store<C>,
    arena: &Arena,
) -> Result<Link> {
    let link = store.put_value(&arena.to_value()).context("store arena")?;
    ensure!(link == arena.cid(), "arena stored under another CID");
    Ok(link)
}

fn namespace(arena: &Arena) -> Result<String> {
    let decl = arena.decl().context("not a declaration arena")?;
    let components = decl.name.components();
    ensure!(
        components.len() >= 3,
        "declaration {} outside a theory namespace",
        decl.name
    );
    Ok(components[..2].join("."))
}

/// The P01 native tree of `dir` (files only, sorted), stored in `cas`.
fn native_tree(cas: Arc<dyn Cas>, dir: &Path) -> Result<Link> {
    let mut files = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(next) = stack.pop() {
        for entry in fs::read_dir(&next)? {
            let entry = entry?;
            let path = entry.path();
            if entry.file_type()?.is_dir() {
                stack.push(path);
            } else {
                files.push(path);
            }
        }
    }
    files.sort();
    let mut tree = Tree::empty(cas, Profile::CANDIDATE)?;
    for file in files {
        let relative = file
            .strip_prefix(dir)?
            .to_str()
            .context("UTF-8 path")?
            .to_owned();
        let bytes = fs::read(&file)?;
        tree = tree.write(&FsPath::parse(relative.as_bytes())?, &bytes, false)?;
    }
    Ok(tree.root())
}

#[allow(clippy::too_many_arguments)]
fn import_version<C: covalence_cas_trait::Get + covalence_cas_trait::Put>(
    inputs: &Inputs,
    expected: &Json,
    cas: &Arc<dyn Cas>,
    store: &Store<C>,
    repo: &Path,
    label: &str,
    logic: Link,
    evidence: &mut BTreeMap<String, Json>,
) -> Result<Version> {
    let commit = expected["repo"]["commits"][label]["commit"]
        .as_str()
        .context("expected commit")?
        .to_owned();
    let (import, index) = source::import_commit(cas.clone(), repo, &commit)?;
    ensure!(
        to_hex(&import.tree)
            == expected["repo"]["commits"][label]["tree"]
                .as_str()
                .unwrap_or_default(),
        "{label}: tree OID differs from the fixture"
    );
    let src = inputs.work.join(format!("src-{label}"));
    let files = source::checkout(&index, import.tree, &src)?;
    let native = native_tree(cas.clone(), &src)?;
    let build_log = lean::build(&inputs.lean_bin, &src)?;
    let decls = json_list(&expected["declarations"][label])?;
    let decl_refs: Vec<&str> = decls.iter().map(String::as_str).collect();
    let ndjson = lean::export(&inputs.lean_bin, &src, &MODULES, &decl_refs)?;
    let reference = fs::read(inputs.fixture.join(format!("exports/{label}.ndjson")))?;
    let export_sha_matches = ndjson == reference;
    ensure!(
        export_sha_matches,
        "{label}: export from the store-checked-out source differs from fixture/exports/{label}.ndjson"
    );
    let text = String::from_utf8(ndjson).context("UTF-8 export")?;
    let export =
        Export::parse(&text).map_err(|error| anyhow::anyhow!("{label}: parse export: {error}"))?;
    let (axioms, _) = export
        .import_axioms()
        .map_err(|error| anyhow::anyhow!("{label}: axioms: {error}"))?;

    // Theories: every axiom-kind declaration, grouped by its two-component namespace.
    let mut by_namespace: BTreeMap<String, BTreeSet<Link>> = BTreeMap::new();
    for (link, arena) in &axioms {
        put_arena(store, arena)?;
        by_namespace
            .entry(namespace(arena)?)
            .or_default()
            .insert(*link);
    }
    let mut theories = BTreeMap::new();
    for (name, decls) in by_namespace {
        let theory = TheoryV1 { logic, decls };
        let link = store.put(&theory)?;
        theory
            .closed(store)
            .map_err(|error| anyhow::anyhow!("theory {name} not closed: {error}"))?;
        theories.insert(name, (link, theory));
    }

    let mut theorems = BTreeMap::new();
    let mut imports = BTreeMap::new();
    let mut alias_entries = BTreeMap::new();
    for theorem in export
        .import_all()
        .map_err(|error| anyhow::anyhow!("{label}: theorems: {error}"))?
    {
        for arena in theorem.arenas().values() {
            put_arena(store, arena)?;
        }
        let name = theorem.name.to_string();
        let space = theorem.name.components()[..2].join(".");
        let (theory, _) = theories
            .get(&space)
            .with_context(|| format!("no theory for {name}"))?;
        let claim = ClaimV1 {
            logic,
            theory: *theory,
            sentence: theorem.sentence.cid(),
        };
        let claim_link = store.put(&claim)?;
        let witness = WitnessV1 {
            claim: claim_link,
            proof: theorem.proof.cid(),
        };
        let witness_link = store.put(&witness)?;
        let binders = |arena: &Arena| -> BTreeMap<u64, wiki_core::Binder> {
            theorem
                .aliases
                .get(&arena.cid())
                .map(|rows| {
                    rows.iter()
                        .map(|(row, binder)| {
                            (
                                u64::from(row.get()),
                                wiki_core::Binder {
                                    name: binder.name.clone(),
                                    info: wiki_core::BinderInfo::Default,
                                },
                            )
                        })
                        .collect()
                })
                .unwrap_or_default()
        };
        alias_entries.insert(
            theorem.name.components().to_vec(),
            wiki_core::Alias {
                decl: None,
                claim: Some(claim_link),
                witness: Some(witness_link),
                binders: binders(&theorem.sentence),
                proof_binders: Some(binders(&theorem.proof)),
            },
        );
        theorems.insert(name.clone(), (claim_link, witness_link));
        imports.insert(name, theorem);
    }
    for (link, arena) in &axioms {
        let decl = arena.decl().context("axiom arena")?;
        alias_entries.insert(
            decl.name.components().to_vec(),
            wiki_core::Alias {
                decl: Some(*link),
                claim: None,
                witness: None,
                binders: BTreeMap::new(),
                proof_binders: None,
            },
        );
    }
    let aliases = AliasesV1 {
        entries: alias_entries,
    };
    let aliases_link = store.put(&aliases)?;
    let receipt = ImportReceiptV1 {
        source: SourceRevision {
            object_format: ObjectFormat::Sha1,
            commit: commit.clone(),
            index: import.index_root,
            tree: native,
        },
        importer: ImporterProfile {
            name: "wiki-cli".into(),
            version: env!("CARGO_PKG_VERSION").into(),
            profile: "lean4export-3.1.0 -> arenaV1 (binder names and binder info erased)".into(),
            toolchain: lean::TOOLCHAIN.into(),
        },
        theories: theories.values().map(|(link, _)| *link).collect(),
        claims: theorems.values().map(|(claim, _)| *claim).collect(),
        witnesses: theorems.values().map(|(_, witness)| *witness).collect(),
        aliases: aliases_link,
    };
    let receipt_link = store.put(&receipt)?;
    evidence.insert(
        format!("import_{label}"),
        json!({
            "commit": commit,
            "tree": to_hex(&import.tree),
            "objectsImported": import.objects,
            "p08IndexRoot": import.index_root.to_string(),
            "filesCheckedOutFromStore": files,
            "nativeTree": native.to_string(),
            "leanBuildLogTail": build_log.lines().rev().take(2).collect::<Vec<_>>(),
            "exportIdenticalToFixture": export_sha_matches,
            "theories": theories.iter().map(|(name, (link, theory))| (name.clone(), json!({"theory": link.to_string(), "decls": theory.decls.iter().map(ToString::to_string).collect::<Vec<_>>()}))).collect::<BTreeMap<_, _>>(),
            "theorems": theorems.iter().map(|(name, (claim, witness))| (name.clone(), json!({"claim": claim.to_string(), "witness": witness.to_string(), "sentence": imports[name].sentence.cid().to_string(), "proof": imports[name].proof.cid().to_string()}))).collect::<BTreeMap<_, _>>(),
            "receipt": receipt_link.to_string(),
            "aliases": aliases_link.to_string(),
        }),
    );
    Ok(Version {
        theories,
        theorems,
        imports,
        receipt: receipt_link,
    })
}

fn put_raw_file<C: covalence_cas_trait::Get + covalence_cas_trait::Put>(
    store: &Store<C>,
    path: &Path,
) -> Result<(Link, usize)> {
    let bytes = fs::read(path).with_context(|| format!("read {}", path.display()))?;
    let link = store.put_raw(bytes.clone())?;
    ensure!(
        link == wiki_host::code_cid(&bytes),
        "raw CID mismatch for {}",
        path.display()
    );
    Ok((link, bytes.len()))
}

fn epoch_for<C: covalence_cas_trait::Get + covalence_cas_trait::Put>(
    store: &Store<C>,
    code: Link,
    docs: (Link, Link, Link),
    logic: Link,
    version: u64,
    corpus: &CorpusV1,
) -> Result<CheckerEpoch> {
    let corpus_link = store.put(corpus)?;
    let state = StateV1 {
        version,
        corpus: corpus_link,
    };
    let state_link = store.put(&state)?;
    let checker = CheckerV1 {
        code,
        abi: docs.0,
        theory: logic,
        semantics: docs.1,
        schema: docs.2,
        state: state_link,
    };
    store.put(&checker)?;
    Ok(CheckerEpoch::new(checker, state, corpus.clone())?)
}

fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Accepted => "accepted",
        Outcome::Rejected => "rejected",
    }
}

fn check_json(link: &Link, check: &CheckV1) -> Json {
    json!({
        "check": link.to_string(),
        "claim": check.claim.to_string(),
        "witness": check.witness.to_string(),
        "checker": check.checker.to_string(),
        "outcome": outcome_name(&check.outcome),
        "error": check.report.error,
        "axiomsUsed": check.report.axioms_used,
        "assumptions": check.assumptions.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "dependencies": check.dependencies.iter().map(ToString::to_string).collect::<Vec<_>>(),
    })
}

/// Run the scenario; returns the evidence document (also written to `out/evidence.json`).
pub fn run(inputs: &Inputs) -> Result<Json> {
    ensure!(!inputs.work.exists(), "{} exists", inputs.work.display());
    ensure!(!inputs.out.exists(), "{} exists", inputs.out.display());
    fs::create_dir_all(&inputs.work)?;
    let expected: Json = serde_json::from_slice(&fs::read(inputs.fixture.join("expected.json"))?)?;
    let mut evidence: BTreeMap<String, Json> = BTreeMap::new();
    evidence.insert(
        "toolchain".into(),
        json!({"pin": lean::TOOLCHAIN, "lean": lean::version(&inputs.lean_bin)?}),
    );

    // 1. The fixture repository.
    let repo = inputs.work.join("repo");
    let output = Command::new("bash")
        .arg(inputs.fixture.join("build-repo.sh"))
        .arg(&repo)
        .output()
        .context("run build-repo.sh")?;
    ensure!(
        output.status.success(),
        "build-repo.sh failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    evidence.insert(
        "buildRepo".into(),
        json!(String::from_utf8_lossy(&output.stdout).trim()),
    );

    let cas: Arc<dyn Cas> = MemoryCas::default().into_dyn();
    let store = Store::new(cas.clone());
    let logic = LogicV1 {
        name: "lean4-kernel".into(),
        profile: "lean4-kernel-v1".into(),
        arena: wiki_arena::ARENA_TYPE.into(),
        features: BTreeMap::from([
            ("inductives".into(), false),
            ("quotients".into(), false),
            ("natLiterals".into(), false),
            ("stringLiterals".into(), false),
        ]),
    };
    let logic_link = store.put(&logic)?;

    // 2. Both versions.
    let v1 = import_version(
        inputs,
        &expected,
        &cas,
        &store,
        &repo,
        "v1",
        logic_link,
        &mut evidence,
    )?;
    let v2 = import_version(
        inputs,
        &expected,
        &cas,
        &store,
        &repo,
        "v2",
        logic_link,
        &mut evidence,
    )?;
    let order = |version: &Version| version.theories["Wiki.Order"].0;
    let relation = |version: &Version| version.theories["Wiki.Relation"].0;
    let claim = |version: &Version, name: &str| version.theorems[name].0;
    let witness = |version: &Version, name: &str| version.theorems[name].1;
    let sentence = |version: &Version, name: &str| version.imports[name].sentence.cid();

    let identity = json!({
        "orderTheoryUnchanged": order(&v1) == order(&v2),
        "relationTheoryChanged": relation(&v1) != relation(&v2),
        "binderRename": {
            "le_trans3_v1_vs_le_trans3'_v1_sameSentence": sentence(&v1, "Wiki.Order.le_trans3") == sentence(&v1, "Wiki.Order.le_trans3'"),
            "le_trans3_v1_vs_v2_sameSentence": sentence(&v1, "Wiki.Order.le_trans3") == sentence(&v2, "Wiki.Order.le_trans3"),
            "le_trans3_v1_vs_v2_sameClaim": claim(&v1, "Wiki.Order.le_trans3") == claim(&v2, "Wiki.Order.le_trans3"),
            "le_trans3_v1_vs_v2_sameWitness": witness(&v1, "Wiki.Order.le_trans3") == witness(&v2, "Wiki.Order.le_trans3"),
        },
        "twoWitnessesOneClaim": {
            "sameClaim": claim(&v1, "Wiki.Order.le_trans3") == claim(&v1, "Wiki.Order.le_trans3'"),
            "differentWitness": witness(&v1, "Wiki.Order.le_trans3") != witness(&v1, "Wiki.Order.le_trans3'"),
        },
        "changedAxiom": {
            "R_swap_sameSentence": sentence(&v1, "Wiki.Relation.R_swap") == sentence(&v2, "Wiki.Relation.R_swap"),
            "R_swap_differentClaim": claim(&v1, "Wiki.Relation.R_swap") != claim(&v2, "Wiki.Relation.R_swap"),
        },
    });
    for (path, value) in [
        (
            "binder rename keeps the sentence",
            &identity["binderRename"]["le_trans3_v1_vs_v2_sameSentence"],
        ),
        (
            "binder rename keeps the claim",
            &identity["binderRename"]["le_trans3_v1_vs_v2_sameClaim"],
        ),
        (
            "alpha-equivalent theorems share a sentence",
            &identity["binderRename"]["le_trans3_v1_vs_le_trans3'_v1_sameSentence"],
        ),
        (
            "two witnesses for one claim",
            &identity["twoWitnessesOneClaim"]["sameClaim"],
        ),
        (
            "two witnesses differ",
            &identity["twoWitnessesOneClaim"]["differentWitness"],
        ),
        (
            "changed axiom keeps the printed sentence",
            &identity["changedAxiom"]["R_swap_sameSentence"],
        ),
        (
            "changed axiom changes the claim",
            &identity["changedAxiom"]["R_swap_differentClaim"],
        ),
        (
            "unchanged theory keeps its CID",
            &identity["orderTheoryUnchanged"],
        ),
    ] {
        ensure!(
            value.as_bool() == Some(true),
            "identity check failed: {path}"
        );
    }
    evidence.insert("identity".into(), identity);

    // A wrong witness with exact inputs: v2's le_trans3 proof offered for v2's le_trans4 claim.
    // Every import is in the Order theory, so the kernel decides it: a type mismatch.
    let mismatched = WitnessV1 {
        claim: claim(&v2, "Wiki.Order.le_trans4"),
        proof: v2.imports["Wiki.Order.le_trans3"].proof.cid(),
    };
    let mismatched_link = store.put(&mismatched)?;
    // A wrong witness outside the exact inputs: v1's R_swap proof offered for v2's R_swap claim.
    // The proof imports v1's R_symm, which v2's theory does not contain: no verdict.
    let wrong = WitnessV1 {
        claim: claim(&v2, "Wiki.Relation.R_swap"),
        proof: v1.imports["Wiki.Relation.R_swap"].proof.cid(),
    };
    let wrong_link = store.put(&wrong)?;

    // 3. Checker epoch 1.
    let docs = (
        store.put_raw(ABI.as_bytes().to_vec())?,
        store.put_raw(SEMANTICS.as_bytes().to_vec())?,
        store.put_raw(SCHEMA.as_bytes().to_vec())?,
    );
    let (code_v1, size_v1) = put_raw_file(&store, &inputs.wasm_v1)?;
    let (code_successor, size_successor) = put_raw_file(&store, &inputs.wasm_successor)?;
    let (code_malicious, size_malicious) = put_raw_file(&store, &inputs.wasm_malicious)?;
    let permitted: BTreeSet<String> = json_list(&expected["axioms"])?.into_iter().collect();
    let config = CheckConfig {
        permitted_axioms: permitted.clone(),
        fuel: FUEL,
    };
    let corpus = CorpusV1 {
        config: config.clone(),
        witnesses: [
            witness(&v1, "Wiki.Order.le_trans3"),
            witness(&v1, "Wiki.Order.le_trans3'"),
            witness(&v1, "Wiki.Relation.R_swap"),
            witness(&v2, "Wiki.Relation.R_swap"),
            witness(&v2, "Wiki.Order.le_trans4"),
            mismatched_link,
        ]
        .into_iter()
        .collect(),
    };
    let epoch1 = epoch_for(&store, code_v1, docs, logic_link, 1, &corpus)?;
    let wasm = WasmChecker::new(&store);

    let mut checks: BTreeMap<String, (Link, CheckV1)> = BTreeMap::new();
    let cases: Vec<(String, Link)> = vec![
        ("v1 le_trans3".into(), witness(&v1, "Wiki.Order.le_trans3")),
        (
            "v1 le_trans3'".into(),
            witness(&v1, "Wiki.Order.le_trans3'"),
        ),
        ("v1 R_swap".into(), witness(&v1, "Wiki.Relation.R_swap")),
        ("v2 R_swap".into(), witness(&v2, "Wiki.Relation.R_swap")),
        ("v2 le_trans4".into(), witness(&v2, "Wiki.Order.le_trans4")),
        (
            "v2 le_trans3 proof for the le_trans4 claim".into(),
            mismatched_link,
        ),
    ];
    for (name, link) in &cases {
        let (check_link, check) = run_check(&store, &wasm, &epoch1, link, &config)
            .map_err(|error| anyhow::anyhow!("check {name}: {error}"))?;
        checks.insert(name.clone(), (check_link, check));
    }
    ensure!(
        checks["v2 le_trans3 proof for the le_trans4 claim"]
            .1
            .outcome
            == Outcome::Rejected,
        "the mismatched witness was not rejected"
    );
    // The v1 proof for the v2 claim: no verdict in exact mode, so no check record. Its kernel
    // rejection is shown by a diagnostic by-name recheck, never admissible evidence.
    let exact = match run_check(&store, &wasm, &epoch1, &wrong_link, &config) {
        Ok((_, check)) => bail!(
            "the v1 R_swap proof for the v2 claim got a verdict with exact inputs: {:?}",
            check.outcome
        ),
        Err(error) => error.to_string(),
    };
    let diagnosis = wasm.diagnose_witness(&epoch1, &wrong_link, &config)?;
    let diagnosed = format!("{:?}", diagnosis.outcome);
    ensure!(
        diagnosed.starts_with("Rejected"),
        "the diagnostic recheck of the v1 R_swap proof was not a kernel rejection: {diagnosed}"
    );
    evidence.insert("outsideExactInputs".into(), json!({
        "case": "v1 R_swap proof for the v2 claim",
        "witness": wrong_link.to_string(),
        "exact": {"verdict": null, "error": exact},
        "diagnosticByName": {"outcome": diagnosed, "resolution": format!("{:?}", diagnosis.resolution), "admissible": false,
            "note": "diagnostic recheck resolving imports by name: shows the kernel rejection, never a check record or admission evidence"},
    }));
    for name in [
        "v1 le_trans3",
        "v1 le_trans3'",
        "v1 R_swap",
        "v2 R_swap",
        "v2 le_trans4",
    ] {
        ensure!(
            checks[name].1.outcome == Outcome::Accepted,
            "{name} was not accepted"
        );
    }
    ensure!(
        !checks["v2 le_trans4"].1.assumptions.is_empty(),
        "le_trans4 should assume le_trans3"
    );

    // Dependency-sensitive replay inside the checker: independent axioms in both orders, and a
    // replay with an unsatisfied dependency.
    let le_trans3 = &v1.imports["Wiki.Order.le_trans3"];
    let order_decls: Vec<Link> = v1.theories["Wiki.Order"].1.decls.iter().copied().collect();
    let mut names: BTreeMap<Link, String> = BTreeMap::new();
    let mut order_arenas: BTreeMap<Link, Arena> = BTreeMap::new();
    for link in &order_decls {
        let arena =
            Arena::decode(&store.read(link)?).map_err(|error| anyhow::anyhow!("{error}"))?;
        names.insert(
            *link,
            arena.decl().context("theory declaration")?.name.to_string(),
        );
        order_arenas.insert(*link, arena);
    }
    let mut all_order = order_arenas.clone();
    all_order.extend(le_trans3.arenas());
    let by_name = |name: &str| {
        order_decls
            .iter()
            .copied()
            .find(|link| names.get(link).map(String::as_str) == Some(name))
    };
    let order_closure = wasm.closure(
        order_decls
            .iter()
            .copied()
            .chain([le_trans3.sentence.cid(), le_trans3.proof.cid()]),
    )?;
    let replay_request = |order: Option<Vec<Link>>, theory: Vec<Link>| -> Result<Vec<u8>> {
        CheckRequest::new(
            order_closure.values().cloned(),
            theory,
            le_trans3.sentence.cid(),
            le_trans3.proof.cid(),
            permitted.iter().cloned(),
            order,
        )
        .encode()
        .map_err(|error| anyhow::anyhow!("{error}"))
    };
    let (alpha, le, le_refl, le_trans) = (
        by_name("Wiki.Order.α").context("α")?,
        by_name("Wiki.Order.le").context("le")?,
        by_name("Wiki.Order.le_refl").context("le_refl")?,
        by_name("Wiki.Order.le_trans").context("le_trans")?,
    );
    let mut replays = BTreeMap::new();
    for (name, order, theory) in [
        (
            "le_refl before le_trans",
            Some(vec![alpha, le, le_refl, le_trans]),
            order_decls.clone(),
        ),
        (
            "le_trans before le_refl",
            Some(vec![alpha, le, le_trans, le_refl]),
            order_decls.clone(),
        ),
        (
            "le_trans missing",
            Some(vec![alpha, le, le_refl]),
            vec![alpha, le, le_refl],
        ),
    ] {
        let request = replay_request(order, theory)?;
        let (response, run) = wasm.run_request(&code_v1, &request, FUEL)?;
        replays.insert(
            name,
            (
                response
                    .encode()
                    .map_err(|error| anyhow::anyhow!("{error}"))?,
                run.fuel_consumed,
                format!("{:?}", response.outcome),
            ),
        );
    }
    ensure!(
        replays["le_refl before le_trans"].0 == replays["le_trans before le_refl"].0,
        "replay order changed the response"
    );
    // With exact inputs, an environment without le_trans leaves the proof unresolved (no verdict).
    ensure!(
        replays["le_trans missing"].2.starts_with("Unresolved"),
        "a replay with an unsatisfied dependency was not unresolved: {}",
        replays["le_trans missing"].2
    );
    // The diagnostic by-name recheck of the same request reaches the kernel, which rejects it.
    let missing = CheckRequest::decode(&replay_request(
        Some(vec![alpha, le, le_refl]),
        vec![alpha, le, le_refl],
    )?)
    .map_err(|error| anyhow::anyhow!("{error}"))?
    .diagnostic_by_name()
    .encode()
    .map_err(|error| anyhow::anyhow!("{error}"))?;
    let (diagnosed, diagnosed_run) = wasm.diagnose_request(&code_v1, &missing, FUEL)?;
    ensure!(
        matches!(diagnosed.outcome, WireOutcome::Rejected { .. }),
        "the diagnostic recheck without le_trans was not a kernel rejection: {:?}",
        diagnosed.outcome
    );
    replays.insert(
        "le_trans missing (diagnostic by name, not admissible)",
        (
            diagnosed
                .encode()
                .map_err(|error| anyhow::anyhow!("{error}"))?,
            diagnosed_run.fuel_consumed,
            format!("{:?}", diagnosed.outcome),
        ),
    );
    evidence.insert(
        "dependencySensitiveReplay".into(),
        json!(replays.iter().map(|(name, (bytes, fuel, outcome))| (name.to_string(), json!({"outcome": outcome, "fuel": fuel, "responseCid": wiki_arena::drisl_cid(bytes).to_string()}))).collect::<BTreeMap<_, _>>()),
    );

    // 4. Judgments and admission.
    let issuer = test_issuer::record();
    let issuer_link = store.put(&issuer)?;
    let key = test_issuer::signing_key();
    let mut judgments: BTreeMap<String, Link> = BTreeMap::new();
    for (name, (check_link, check)) in &checks {
        let claim_record = store.get::<ClaimV1>(&check.claim)?;
        let judgment = sign_judgment(&key, issuer_link, *check_link, claim_record.theory)?;
        judgments.insert(name.clone(), store.put(&judgment)?);
    }
    let policy = PolicyV1 {
        logic: logic_link,
        issuers: BTreeSet::from([issuer_link]),
        checker: epoch1.manifest(),
        permitted_axioms: permitted.clone(),
        require_fresh_dependencies: true,
    };
    let policy_link = store.put(&policy)?;

    let mut admissions = Vec::new();
    let mut try_admit = |context: &mut AdmissionContext,
                         snapshot: &str,
                         name: &str,
                         policy: &PolicyV1,
                         judgments: &BTreeMap<String, Link>|
     -> Result<bool> {
        let evidence = Evidence::load(&store, &judgments[name])
            .map_err(|error| anyhow::anyhow!("load {name}: {error}"))?;
        match admit(policy, &evidence, context) {
            Ok(admitted) => {
                context
                    .record(admitted)
                    .map_err(|error| anyhow::anyhow!("{error}"))?;
                admissions
                    .push(json!({"snapshot": snapshot, "judgment": name, "result": "admitted"}));
                Ok(true)
            }
            Err(rejection) => {
                context.add_judgment(judgments[name]);
                admissions.push(json!({"snapshot": snapshot, "judgment": name, "result": "rejected", "reason": format!("{rejection:?}"), "display": rejection.to_string()}));
                Ok(false)
            }
        }
    };

    let mut context1 = AdmissionContext::new(&epoch1);
    context1
        .add_theory(&store, &v1.theories["Wiki.Order"].0)
        .map_err(|error| anyhow::anyhow!("context1 theory: {error}"))?;
    context1
        .add_theory(&store, &v1.theories["Wiki.Relation"].0)
        .map_err(|error| anyhow::anyhow!("context1 theory: {error}"))?;
    for (claim_link, witness_link) in v1.theorems.values() {
        context1.add_claim(*claim_link);
        context1.add_witness(*witness_link);
    }
    for name in ["v1 le_trans3", "v1 le_trans3'", "v1 R_swap"] {
        ensure!(
            try_admit(&mut context1, "v1", name, &policy, &judgments)?,
            "{name} not admitted into v1"
        );
    }
    let snapshot1 = context1.snapshot(v1.receipt, policy_link, None)?;
    let snapshot1_link = store.put(&snapshot1)?;

    let mut context2 = AdmissionContext::new(&epoch1);
    context2
        .add_theory(&store, &v2.theories["Wiki.Order"].0)
        .map_err(|error| anyhow::anyhow!("context2 theory: {error}"))?;
    context2
        .add_theory(&store, &v2.theories["Wiki.Relation"].0)
        .map_err(|error| anyhow::anyhow!("context2 theory: {error}"))?;
    for (claim_link, witness_link) in v2.theorems.values() {
        context2.add_claim(*claim_link);
        context2.add_witness(*witness_link);
    }
    ensure!(
        !try_admit(&mut context2, "v2", "v2 le_trans4", &policy, &judgments)?,
        "le_trans4 admitted before its lemma"
    );
    ensure!(
        try_admit(&mut context2, "v2", "v1 le_trans3", &policy, &judgments)?,
        "v1 evidence for the unchanged le_trans3 claim was not reused in v2"
    );
    ensure!(
        try_admit(&mut context2, "v2", "v1 le_trans3'", &policy, &judgments)?,
        "second witness not admitted into v2"
    );
    ensure!(
        try_admit(&mut context2, "v2", "v2 le_trans4", &policy, &judgments)?,
        "le_trans4 not admitted after its lemma"
    );
    ensure!(
        !try_admit(&mut context2, "v2", "v1 R_swap", &policy, &judgments)?,
        "stale v1 R_swap evidence was admitted into v2"
    );
    ensure!(
        !try_admit(
            &mut context2,
            "v2",
            "v2 le_trans3 proof for the le_trans4 claim",
            &policy,
            &judgments
        )?,
        "a rejected check was admitted"
    );
    ensure!(
        try_admit(&mut context2, "v2", "v2 R_swap", &policy, &judgments)?,
        "v2 R_swap not admitted"
    );
    context2.add_check(checks["v2 le_trans3 proof for the le_trans4 claim"].0);
    context2.add_witness(mismatched_link);
    let snapshot2 = context2.snapshot(v2.receipt, policy_link, Some(snapshot1_link))?;
    let snapshot2_link = store.put(&snapshot2)?;
    let replayed = replay(&store, &snapshot2_link, &policy)
        .map_err(|error| anyhow::anyhow!("replay v2: {error}"))?;
    ensure!(
        replayed.rejected.is_empty(),
        "replay rejected admissions: {:?}",
        replayed.rejected
    );

    // 5. Checker upgrades, validated by the current epoch.
    let mut runner = corpus_runner(&store, &wasm);
    let epoch2 = epoch_for(&store, code_successor, docs, logic_link, 2, &corpus)?;
    let upgrade = UpgradeV1 {
        before: epoch1.manifest(),
        after: epoch2.manifest(),
    };
    let upgrade_link = store.put(&upgrade)?;
    let mut verdicts = BTreeMap::new();
    for witness_link in &corpus.witnesses {
        verdicts.insert(
            *witness_link,
            runner(&epoch2, witness_link, &corpus.config)
                .map_err(|error| anyhow::anyhow!("{error}"))?,
        );
    }
    let certificate = CertificateV1 {
        upgrade: upgrade_link,
        verdicts,
    };
    let certificate_link = store.put(&certificate)?;
    // Conformance is evidence, not authorization: the install also needs a transition decision
    // signed by an issuer epoch 1's policy trusts, binding this report, the generation and the
    // successor policy.
    let conformance = validate_upgrade(
        &epoch1,
        &upgrade,
        &epoch2,
        &certificate,
        corpus_runner(&store, &wasm),
    )
    .map_err(|refusal| anyhow::anyhow!("successor refused: {refusal:?}"))?;
    let policy2 = PolicyV1 {
        checker: epoch2.manifest(),
        ..policy.clone()
    };
    let policy2_link = store.put(&policy2)?;
    let mut active = ActiveEpoch::trust_genesis(epoch1.clone(), policy.clone())
        .map_err(|error| anyhow::anyhow!("genesis: {error}"))?;
    let generation = active.generation();
    let unsigned = conformance.decision(issuer_link, policy_link, generation, policy2_link);
    let decision = sign_transition(&key, unsigned.clone())?;
    let decision_link = store.put(&decision)?;
    // Refusal evidence: each leaves the active epoch, policy and generation unchanged.
    let mut transition_refusals = Vec::new();
    let mut refuse = |active: &mut ActiveEpoch,
                      label: &str,
                      expected: u64,
                      link: Link|
     -> Result<()> {
        let before = active.clone();
        match active.install_from(&store, expected, conformance.clone(), &link) {
            Ok(()) => bail!("transition installed with {label}"),
            Err(refusal) => {
                ensure!(
                    *active == before,
                    "{label}: a refused install changed the active epoch"
                );
                transition_refusals.push(json!({"case": label, "decision": link.to_string(), "refusal": format!("{refusal:?}"),
                    "display": refusal.to_string(), "activeUnchanged": true, "generation": active.generation()}));
                Ok(())
            }
        }
    };
    let declining = sign_transition(
        &key,
        TransitionV1 {
            outcome: Outcome::Rejected,
            ..unsigned.clone()
        },
    )?;
    let declining_link = store.put(&declining)?;
    refuse(
        &mut active,
        "a rejecting decision",
        generation,
        declining_link,
    )?;
    let stranger_key = SigningKey::from_bytes(&[7; 32]);
    let stranger = issuer_record(
        "an issuer the epoch-1 policy does not trust",
        &stranger_key.verifying_key(),
    );
    let stranger_link = store.put(&stranger)?;
    let foreign = sign_transition(
        &stranger_key,
        TransitionV1 {
            issuer: stranger_link,
            ..unsigned.clone()
        },
    )?;
    let foreign_link = store.put(&foreign)?;
    refuse(
        &mut active,
        "a decision by a non-policy issuer",
        generation,
        foreign_link,
    )?;
    active
        .install_from(&store, generation, conformance.clone(), &decision_link)
        .map_err(|error| anyhow::anyhow!("install: {error:?}"))?;
    ensure!(
        active.manifest() == epoch2.manifest(),
        "the successor is not active"
    );
    ensure!(
        active.policy_link() == policy2_link && active.generation() == generation + 1,
        "the install did not adopt the successor policy"
    );
    ensure!(
        active.decisions() == [decision_link],
        "the install did not record its decision"
    );
    // The same decision replayed at the next generation (stale) is refused.
    let installed = active.generation();
    refuse(
        &mut active,
        "the installed decision replayed at the current generation",
        installed,
        decision_link,
    )?;
    refuse(
        &mut active,
        "the installed decision replayed at its own, now stale, generation",
        generation,
        decision_link,
    )?;
    ensure!(
        active.manifest() == epoch2.manifest() && active.generation() == installed,
        "a replayed decision changed the epoch"
    );

    // The malicious successor, proposed against the now-active epoch 2: an honest certificate
    // (it really accepts everything) and a lying one (it claims epoch 2's verdicts).
    let epoch3 = epoch_for(&store, code_malicious, docs, logic_link, 3, &corpus)?;
    let malicious_upgrade = UpgradeV1 {
        before: epoch2.manifest(),
        after: epoch3.manifest(),
    };
    let malicious_upgrade_link = store.put(&malicious_upgrade)?;
    let mut honest = BTreeMap::new();
    for witness_link in &corpus.witnesses {
        honest.insert(
            *witness_link,
            runner(&epoch3, witness_link, &corpus.config)
                .map_err(|error| anyhow::anyhow!("{error}"))?,
        );
    }
    ensure!(
        honest[&mismatched_link] == Outcome::Accepted,
        "the malicious checker should accept the mismatched witness"
    );
    let honest_certificate = CertificateV1 {
        upgrade: malicious_upgrade_link,
        verdicts: honest,
    };
    let lying_certificate = CertificateV1 {
        upgrade: malicious_upgrade_link,
        verdicts: certificate.verdicts.clone(),
    };
    let mut refusals = Vec::new();
    for (label, certificate) in [
        ("honest certificate", &honest_certificate),
        ("lying certificate", &lying_certificate),
    ] {
        let certificate_link = store.put(certificate)?;
        match validate_upgrade(&epoch2, &malicious_upgrade, &epoch3, certificate, corpus_runner(&store, &wasm)) {
            Ok(_) => bail!("malicious successor accepted with the {label}"),
            Err(refusal) => refusals.push(json!({"certificate": label, "certificateCid": certificate_link.to_string(), "refusal": format!("{refusal:?}")})),
        }
    }
    // A stale upgrade (based on epoch 1 after epoch 2 became active) cannot be installed either.
    let stale = matches!(
        validate_upgrade(
            &epoch2,
            &upgrade,
            &epoch2,
            &certificate,
            corpus_runner(&store, &wasm)
        ),
        Err(Refusal::WrongBase { .. })
    );
    ensure!(
        stale,
        "an upgrade based on a superseded epoch was not refused"
    );
    drop(runner);

    // Recheck v2 under the successor and build the snapshot published after the upgrade.
    let mut context3 = AdmissionContext::new(&epoch2);
    context3
        .add_theory(&store, &v2.theories["Wiki.Order"].0)
        .map_err(|error| anyhow::anyhow!("context3 theory: {error}"))?;
    context3
        .add_theory(&store, &v2.theories["Wiki.Relation"].0)
        .map_err(|error| anyhow::anyhow!("context3 theory: {error}"))?;
    for (claim_link, witness_link) in v2.theorems.values() {
        context3.add_claim(*claim_link);
        context3.add_witness(*witness_link);
    }
    let mut successor_checks = BTreeMap::new();
    for (name, link) in [
        ("e2 le_trans3", witness(&v2, "Wiki.Order.le_trans3")),
        ("e2 le_trans3'", witness(&v2, "Wiki.Order.le_trans3'")),
        ("e2 le_trans4", witness(&v2, "Wiki.Order.le_trans4")),
        ("e2 R_swap", witness(&v2, "Wiki.Relation.R_swap")),
    ] {
        let (check_link, check) = run_check(&store, &wasm, &epoch2, &link, &config)
            .map_err(|error| anyhow::anyhow!("{name}: {error}"))?;
        let claim_record = store.get::<ClaimV1>(&check.claim)?;
        judgments.insert(
            name.into(),
            store.put(&sign_judgment(
                &key,
                issuer_link,
                check_link,
                claim_record.theory,
            )?)?,
        );
        successor_checks.insert(name.to_string(), (check_link, check));
    }
    for name in ["e2 le_trans3", "e2 le_trans3'", "e2 le_trans4", "e2 R_swap"] {
        ensure!(
            try_admit(
                &mut context3,
                "v2 under epoch 2",
                name,
                &policy2,
                &judgments
            )?,
            "{name} not admitted under the successor"
        );
    }
    // Epoch-1 evidence is not admissible once the policy pins epoch 2.
    ensure!(
        !try_admit(
            &mut context3,
            "v2 under epoch 2",
            "v2 R_swap",
            &policy2,
            &judgments
        )?,
        "epoch-1 evidence admitted under the epoch-2 policy"
    );
    let snapshot3 = context3.snapshot(v2.receipt, policy2_link, Some(snapshot2_link))?;
    let snapshot3_link = store.put(&snapshot3)?;

    // 6. Storage lifetimes: two checker jobs share the imported Order declarations.
    let job_a = &v1.imports["Wiki.Order.le_trans3"];
    let job_b_name = "Wiki.Order.le_trans3'";
    let job_b = &v1.imports[job_b_name];
    let ordered = wiki_arena::ndjson::dependency_order(&order_decls, &all_order)
        .map_err(|error| anyhow::anyhow!("{error}"))?;
    let drisl = |link: &Link| -> Result<(Codec, Vec<u8>)> {
        Ok((Codec::Drisl, store.read(link)?.to_vec()))
    };
    let import_blocks = ordered.iter().map(drisl).collect::<Result<Vec<_>>>()?;
    let request_a = CheckRequest::new(
        wasm.closure(
            order_decls
                .iter()
                .copied()
                .chain([job_a.sentence.cid(), job_a.proof.cid()]),
        )?
        .into_values(),
        order_decls.clone(),
        job_a.sentence.cid(),
        job_a.proof.cid(),
        permitted.iter().cloned(),
        None,
    )
    .encode()
    .map_err(|error| anyhow::anyhow!("{error}"))?;
    let ndjson_a = write_ndjson(
        &order_decls,
        Some((&job_a.sentence, &job_a.proof)),
        &all_order,
    )
    .map_err(|error| anyhow::anyhow!("{error}"))?;
    let temporaries = vec![
        (Codec::Drisl, request_a),
        (Codec::Raw, ndjson_a.into_bytes()),
    ];
    let result_links = [
        logic_link,
        order(&v1),
        job_b.sentence.cid(),
        claim(&v1, job_b_name),
        job_b.proof.cid(),
        witness(&v1, job_b_name),
    ];
    let result = result_links.iter().map(drisl).collect::<Result<Vec<_>>>()?;
    let shared = SharedImport {
        import: import_blocks,
        temporaries,
        result,
    };
    let mut lifetimes = BTreeMap::new();
    for (label, backend) in [
        ("collecting", Backend::Collecting),
        ("retention-only", Backend::RetentionOnly),
    ] {
        let outcome = wiki_store::fixture::two_checkers_share_an_import(backend, &shared)
            .map_err(|error| anyhow::anyhow!("lifetimes ({label}): {error}"))?;
        lifetimes.insert(label, lifetime_json(&outcome));
    }
    evidence.insert("scopedLifetimes".into(), json!(lifetimes));

    // 7. Blocks and evidence.
    let budget = wiki_core::Budget {
        max_blocks: 100_000,
        max_bytes: 1 << 30,
    };
    let mut keep = BTreeSet::new();
    let mut walks = BTreeMap::new();
    for (label, root, expect) in [
        (
            "snapshot v1",
            snapshot1_link,
            Expect::Record(SnapshotV1::TYPE),
        ),
        (
            "snapshot v2",
            snapshot2_link,
            Expect::Record(SnapshotV1::TYPE),
        ),
        (
            "snapshot v2 under epoch 2",
            snapshot3_link,
            Expect::Record(SnapshotV1::TYPE),
        ),
        (
            "epoch 3 (malicious) manifest",
            epoch3.manifest(),
            Expect::Record(CheckerV1::TYPE),
        ),
        (
            "successor certificate",
            certificate_link,
            Expect::Record(CertificateV1::TYPE),
        ),
        (
            "epoch 2 transition decision",
            decision_link,
            Expect::Record(TransitionV1::TYPE),
        ),
        (
            "declining transition decision",
            declining_link,
            Expect::Record(TransitionV1::TYPE),
        ),
        (
            "untrusted-issuer transition decision",
            foreign_link,
            Expect::Record(TransitionV1::TYPE),
        ),
        (
            "malicious upgrade",
            malicious_upgrade_link,
            Expect::Record(UpgradeV1::TYPE),
        ),
    ] {
        let walked = walk(&store, Edge { link: root, expect }, budget);
        ensure!(
            walked.is_complete(),
            "{label}: closure incomplete: {:?} {:?}",
            walked.problems,
            walked.frontier
        );
        walks.insert(label, json!({"root": root.to_string(), "blocks": walked.blocks.len(), "bytes": walked.bytes, "external": walked.external.iter().map(ToString::to_string).collect::<Vec<_>>()}));
        keep.extend(walked.links());
    }
    // Refusal evidence that nothing else links: the malicious certificates.
    keep.insert(store.put(&honest_certificate)?);
    keep.insert(store.put(&lying_certificate)?);
    // The typed walk names the source index and projected tree but does not retain them. A
    // publication must retain the exact source too, so close over every link, as P06 does.
    let roots: Vec<Link> = keep.iter().copied().collect();
    let everything = generic_closure(&store, roots)?;
    evidence.insert(
        "publishedClosure".into(),
        json!({"blocks": everything.len(), "typedBlocks": keep.len()}),
    );
    keep.extend(everything);
    for link in &keep {
        blocks::write(&inputs.out, link, &store.read(link)?)?;
    }

    let runs = wasm.log();
    evidence.insert("logic".into(), json!(logic_link.to_string()));
    evidence.insert("issuer".into(), json!({"issuer": issuer_link.to_string(), "name": issuer.name, "note": "TEST issuer: published seed, never a production key"}));
    evidence.insert("checkers".into(), json!({
        "epoch1": {"manifest": epoch1.manifest().to_string(), "code": code_v1.to_string(), "bytes": size_v1},
        "epoch2": {"manifest": epoch2.manifest().to_string(), "code": code_successor.to_string(), "bytes": size_successor, "upgrade": upgrade_link.to_string(), "certificate": certificate_link.to_string(), "installed": true,
            "transition": {
                "decision": decision_link.to_string(), "issuer": decision.issuer.to_string(), "generation": decision.generation,
                "policyBefore": decision.policy.to_string(), "policyAfter": decision.successor_policy.to_string(),
                "before": decision.before.to_string(), "after": decision.after.to_string(), "upgrade": decision.upgrade.to_string(),
                "certificate": decision.certificate.to_string(), "corpus": decision.corpus.to_string(),
                "outcome": outcome_name(&decision.outcome), "activeGeneration": active.generation(),
                "note": "conformance on the pinned corpus is executable evidence, not a soundness proof; the signed decision authorizes the install",
            },
            "transitionRefusals": transition_refusals},
        "epoch3": {"manifest": epoch3.manifest().to_string(), "code": code_malicious.to_string(), "bytes": size_malicious, "upgrade": malicious_upgrade_link.to_string(), "installed": false, "refusals": refusals, "staleUpgradeRefused": stale},
        "abi": docs.0.to_string(), "semantics": docs.1.to_string(), "schema": docs.2.to_string(),
        "corpus": epoch1.state().corpus.to_string(),
    }));
    evidence.insert(
        "checks".into(),
        json!(
            checks
                .iter()
                .chain(successor_checks.iter())
                .map(|(name, (link, check))| (name.clone(), check_json(link, check)))
                .collect::<BTreeMap<_, _>>()
        ),
    );
    evidence.insert(
        "judgments".into(),
        json!(
            judgments
                .iter()
                .map(|(name, link)| (name.clone(), link.to_string()))
                .collect::<BTreeMap<_, _>>()
        ),
    );
    evidence.insert("admissions".into(), json!(admissions));
    evidence.insert(
        "policies".into(),
        json!({"epoch1": policy_link.to_string(), "epoch2": policy2_link.to_string()}),
    );
    evidence.insert("snapshots".into(), json!({
        "v1": {"snapshot": snapshot1_link.to_string(), "admitted": snapshot1.admitted.len()},
        "v2": {"snapshot": snapshot2_link.to_string(), "admitted": snapshot2.admitted.len(), "previous": snapshot1_link.to_string(), "replayRejected": replayed.rejected.len()},
        "v2-epoch2": {"snapshot": snapshot3_link.to_string(), "admitted": snapshot3.admitted.len(), "previous": snapshot2_link.to_string()},
    }));
    evidence.insert("closures".into(), json!(walks));
    evidence.insert("runs".into(), json!(runs.iter().map(|run| json!({"epoch": run.epoch.to_string(), "witness": run.witness.to_string(), "fuel": run.fuel, "viaPanic": run.via_panic, "outcome": run.outcome})).collect::<Vec<_>>()));
    evidence.insert("blocksWritten".into(), json!(keep.len()));
    let document = json!(evidence);
    fs::write(
        inputs.out.join("evidence.json"),
        serde_json::to_vec_pretty(&document)?,
    )?;
    Ok(document)
}

/// The storage-lifetime fixture's outcome, with each job's scope named by its role: the scope
/// numbers depend on which job thread opened first, so they are not evidence.
fn lifetime_json(outcome: &wiki_store::fixture::Outcome) -> Json {
    let cids = |set: &BTreeSet<covalence_lib_cid::Cid<covalence_lib_cid::Bdasl>>| {
        set.iter().map(ToString::to_string).collect::<Vec<_>>()
    };
    let reason = |reason: &wiki_store::Reason| match reason {
        wiki_store::Reason::Claim(scope) if *scope == outcome.job_a => {
            "claim: job A (wrote the temporaries)".to_owned()
        }
        wiki_store::Reason::Claim(scope) if *scope == outcome.job_b => {
            "claim: job B (wrote the result)".to_owned()
        }
        wiki_store::Reason::Claim(_) => "claim: another scope".to_owned(),
        wiki_store::Reason::Pin(name) => format!("pin: {name}"),
    };
    let report = |report: &wiki_store::CollectReport| {
        json!({
            "reclaimed": cids(&report.reclaimed),
            "retained": cids(&report.retained),
            "liveByReason": report.live_by_reason.iter().map(|(why, set)| (reason(why), json!(cids(set)))).collect::<BTreeMap<_, _>>(),
        })
    };
    json!({
        "reclaims": outcome.capabilities.reclaims,
        "importRoot": outcome.import_root.to_string(),
        "temporaries": cids(&outcome.temporaries),
        "published": outcome.published.to_string(),
        "publishedClosure": cids(&outcome.published_closure),
        "whileOpen": report(&outcome.while_open),
        "unmarked": cids(&outcome.unmarked),
        "afterClose": report(&outcome.after_close),
    })
}

/// Every block reachable from `roots` through tag-42 links (DRISL) in `cas`; raw blocks are leaves.
fn generic_closure<C: covalence_cas_trait::Get + covalence_cas_trait::Put>(
    store: &Store<C>,
    roots: Vec<Link>,
) -> Result<BTreeSet<Link>> {
    let mut seen = BTreeSet::new();
    let mut stack = roots;
    while let Some(link) = stack.pop() {
        if !seen.insert(link) {
            continue;
        }
        let bytes = store.read(&link).with_context(|| format!("block {link}"))?;
        if link.codec() == Codec::Drisl.code() {
            let value = covalence_lib_dasl::Value::decode(&bytes)?;
            let mut pending = vec![&value];
            while let Some(next) = pending.pop() {
                match next {
                    covalence_lib_dasl::Value::Link(child) => stack.push(*child),
                    covalence_lib_dasl::Value::List(items) => pending.extend(items.iter()),
                    covalence_lib_dasl::Value::Map(entries) => pending.extend(entries.values()),
                    _ => {}
                }
            }
        }
    }
    Ok(seen)
}

/// The `Record` trait is used for CIDs in tests.
pub fn record_cid<R: Record>(record: &R) -> Result<Link> {
    Ok(record.cid()?)
}

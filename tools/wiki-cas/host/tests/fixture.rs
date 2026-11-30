//! The P10 wiki fixture, checked by the release wasm checkers through wiki-host and by the
//! native rlib. Every case asserts that native and wasm v1 give byte-identical responses,
//! that the successor agrees with v1, and that the malicious variant accepts.
//!
//! The three wasm variants are built once per run with checker/build-wasm.sh.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use covalence_lib_data::Bytes;
use wiki_arena::leanexport::{Export, ImportError, TheoremImport};
use wiki_arena::request::{CheckRequest, CheckResponse, Outcome, Resolution};
use wiki_arena::{Arena, DeclKind, Link};
use wiki_host::{Checker, HostError, Run, code_cid};

const FUEL: u64 = 50_000_000_000;

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the workspace")
        .to_owned()
}

struct Variant {
    name: &'static str,
    wasm: Vec<u8>,
    checker: Checker,
}

/// v1, successor and malicious, built in that order into one target directory.
fn variants() -> &'static [Variant; 3] {
    static VARIANTS: OnceLock<[Variant; 3]> = OnceLock::new();
    VARIANTS.get_or_init(|| {
        let target = Path::new(env!("CARGO_TARGET_TMPDIR")).join("wiki-checker-wasm");
        ["v1", "successor", "malicious"].map(|name| {
            let output = Command::new("sh")
                .arg(workspace().join("checker/build-wasm.sh"))
                .arg(name)
                .arg(&target)
                .env("CARGO", env!("CARGO"))
                .output()
                .expect("run build-wasm.sh");
            assert!(
                output.status.success(),
                "building the {name} wasm failed:\n{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let path = String::from_utf8(output.stdout).expect("a UTF-8 path");
            let wasm = std::fs::read(path.trim()).expect("read the wasm");
            let checker = Checker::new(&wasm, &code_cid(&wasm)).expect("the module verifies");
            Variant {
                name,
                wasm,
                checker,
            }
        })
    })
}

fn export(path: &str) -> Export {
    let text = std::fs::read_to_string(workspace().join("fixture/exports").join(path))
        .unwrap_or_else(|error| panic!("fixture/exports/{path}: {error}"));
    Export::parse(&text).unwrap_or_else(|error| panic!("{path}: {error}"))
}

fn theorem(path: &str, name: &str) -> TheoremImport {
    export(path)
        .import_theorem(name)
        .unwrap_or_else(|error| panic!("{path}#{name}: {error}"))
}

/// The axioms of `namespace` in a whole-module export: the theory.
fn theory(path: &str, namespace: &str) -> BTreeMap<Link, Arena> {
    let (axioms, _) = export(path).import_axioms().expect("import the axioms");
    axioms
        .into_iter()
        .filter(|(_, arena)| {
            arena
                .decl()
                .expect("decl")
                .name
                .to_string()
                .starts_with(namespace)
        })
        .collect()
}

fn named(theory: &BTreeMap<Link, Arena>, name: &str) -> Link {
    *theory
        .iter()
        .find(|(_, arena)| arena.decl().expect("decl").name.to_string() == name)
        .unwrap_or_else(|| panic!("no declaration {name}"))
        .0
}

const ORDER_AXIOMS: [&str; 4] = [
    "Wiki.Order.le",
    "Wiki.Order.le_refl",
    "Wiki.Order.le_trans",
    "Wiki.Order.α",
];
const RELATION_AXIOMS: [&str; 3] = ["Wiki.Relation.R", "Wiki.Relation.R_symm", "Wiki.Relation.β"];

struct Case<'a> {
    theory: &'a BTreeMap<Link, Arena>,
    sentence: &'a Arena,
    proof: &'a Arena,
    /// Arenas the proof brings (its imports' closure).
    with: Vec<&'a TheoremImport>,
    permitted: &'a [&'a str],
    order: Option<Vec<Link>>,
}

impl Case<'_> {
    fn request(&self) -> Vec<u8> {
        self.record().encode().expect("a canonical request")
    }

    /// The same request as a diagnostic by-name recheck.
    fn diagnostic_request(&self) -> Vec<u8> {
        self.record()
            .diagnostic_by_name()
            .encode()
            .expect("a canonical request")
    }

    fn record(&self) -> CheckRequest {
        let mut blocks: BTreeMap<Link, Bytes> = BTreeMap::new();
        let mut add = |arena: &Arena| {
            blocks.insert(arena.cid(), Bytes::from(arena.encode()));
        };
        self.theory.values().for_each(&mut add);
        for import in &self.with {
            import.arenas().values().for_each(&mut add);
        }
        add(self.sentence);
        add(self.proof);
        CheckRequest::new(
            blocks.into_values(),
            self.theory.keys().copied(),
            self.sentence.cid(),
            self.proof.cid(),
            self.permitted.iter().map(|a| a.to_string()),
            self.order.clone(),
        )
    }
}

/// Check `request` natively and with all three wasm variants; return the v1 response.
fn check(label: &str, request: &[u8]) -> (CheckResponse, Run) {
    let native = wiki_checker::check(request);
    let [v1, successor, malicious] = variants().each_ref().map(|variant| {
        variant
            .checker
            .check(request, FUEL)
            .unwrap_or_else(|error| panic!("{label}: {} wasm: {error}", variant.name))
    });
    assert_eq!(
        native, v1.response,
        "{label}: native and wasm responses differ"
    );
    let response = CheckResponse::decode(&v1.response).expect("a valid response");
    let next = CheckResponse::decode(&successor.response).expect("a valid response");
    assert_eq!(
        (&next.outcome, &next.axioms_used, &next.dependencies),
        (
            &response.outcome,
            &response.axioms_used,
            &response.dependencies
        ),
        "{label}: the successor disagrees with v1"
    );
    assert_eq!(next.kernel.as_deref(), Some(wiki_checker::KERNEL));
    assert_eq!(response.kernel, None);
    let evil = CheckResponse::decode(&malicious.response).expect("a valid response");
    assert_eq!(
        evil.outcome,
        Outcome::Accepted,
        "{label}: the malicious variant must accept"
    );
    if let Outcome::Rejected { error } = &response.outcome {
        eprintln!("error {label}: {error}");
    }
    eprintln!(
        "fuel {label}: v1 {} successor {} malicious {} (v1 via_panic {})",
        v1.fuel_consumed, successor.fuel_consumed, malicious.fuel_consumed, v1.via_panic
    );
    (response, v1)
}

/// Recheck a diagnostic `request` natively and with v1 and the successor through
/// `Checker::diagnose`; return the v1 response. The admissible path refuses it.
fn diagnose(label: &str, request: &[u8]) -> (CheckResponse, Run) {
    let native = wiki_checker::check(request);
    let [v1, successor, _] = variants().each_ref().map(|variant| {
        let refused = variant.checker.check(request, FUEL);
        assert!(
            matches!(
                refused,
                Err(HostError::Resolution {
                    expected: Resolution::Exact,
                    found: Resolution::DiagnosticByName
                })
            ),
            "{label}: {} wasm: the admissible path took a diagnostic response: {refused:?}",
            variant.name
        );
        variant
            .checker
            .diagnose(request, FUEL)
            .unwrap_or_else(|error| panic!("{label}: {} wasm: {error}", variant.name))
            .run
    });
    assert_eq!(native, v1.response, "{label}: native and wasm differ");
    let response = CheckResponse::decode(&v1.response).expect("a valid response");
    assert_eq!(response.resolution, Resolution::DiagnosticByName);
    assert!(!response.is_exact());
    let next = CheckResponse::decode(&successor.response).expect("a valid response");
    assert_eq!(
        next.outcome, response.outcome,
        "{label}: successor disagrees"
    );
    if let Outcome::Rejected { error } = &response.outcome {
        eprintln!("error {label}: {error}");
    }
    (response, v1)
}

fn names(theory: &BTreeMap<Link, Arena>, links: &[Link]) -> Vec<String> {
    links
        .iter()
        .map(|cid| theory[cid].decl().expect("decl").name.to_string())
        .collect()
}

#[test]
fn alpha_equivalent_statements_share_a_sentence_cid() {
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let b = theorem("v1/le_trans3'.ndjson", "Wiki.Order.le_trans3'");
    let c = theorem("v2/le_trans3.ndjson", "Wiki.Order.le_trans3");
    assert_eq!(a.sentence.cid(), b.sentence.cid());
    assert_eq!(a.sentence.cid(), c.sentence.cid());
    assert_ne!(a.proof.cid(), b.proof.cid(), "different witnesses");
    let whole = export("v1.ndjson")
        .import_theorem("Wiki.Order.le_trans3'")
        .expect("import");
    assert_eq!(whole.sentence.cid(), a.sentence.cid());
    // Binder names live only in aliases: a b c d / p q r s / w x y z.
    let first = |t: &TheoremImport| -> String {
        let aliases = &t.aliases[&t.sentence.cid()];
        let mut binders: Vec<_> = aliases.iter().collect();
        binders.sort_by_key(|(r, _)| std::cmp::Reverse(**r));
        binders
            .iter()
            .take(4)
            .map(|(_, b)| b.name.clone())
            .collect::<Vec<_>>()
            .join(" ")
    };
    assert_eq!(first(&a), "a b c d");
    assert_eq!(first(&b), "p q r s");
    assert_eq!(first(&c), "w x y z");
    // Declaring le_refl and le_trans in swapped order changes no arena.
    let swapped = export("negative/le_refl-le_trans-swapped.ndjson")
        .import_axioms()
        .expect("import")
        .0;
    assert_eq!(
        swapped.keys().collect::<Vec<_>>(),
        export("v1.ndjson")
            .import_axioms()
            .expect("import")
            .0
            .keys()
            .collect::<Vec<_>>()
    );
}

#[test]
fn r_swap_keeps_its_sentence_while_r_symm_changes() {
    let v1 = theorem("v1/R_swap.ndjson", "Wiki.Relation.R_swap");
    let v2 = theorem("v2/R_swap.ndjson", "Wiki.Relation.R_swap");
    assert_eq!(v1.sentence.cid(), v2.sentence.cid());
    let symm = |t: &TheoremImport| named(&t.axioms, "Wiki.Relation.R_symm");
    assert_ne!(symm(&v1), symm(&v2));
    assert_eq!(
        named(&v1.axioms, "Wiki.Relation.R"),
        named(&v2.axioms, "Wiki.Relation.R")
    );
}

#[test]
fn both_le_trans3_witnesses_are_accepted() {
    let theory = theory("v1.ndjson", "Wiki.Order.");
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let b = theorem("v1/le_trans3'.ndjson", "Wiki.Order.le_trans3'");
    for (label, witness) in [("le_trans3", &a), ("le_trans3'", &b)] {
        let case = Case {
            theory: &theory,
            sentence: &a.sentence,
            proof: &witness.proof,
            with: vec![&a, witness],
            permitted: &ORDER_AXIOMS,
            order: None,
        };
        let (response, run) = check(label, &case.request());
        assert_eq!(response.outcome, Outcome::Accepted, "{label}");
        assert!(!run.via_panic);
        assert_eq!(
            response.axioms_used,
            ["Wiki.Order.le", "Wiki.Order.le_trans", "Wiki.Order.α"]
        );
        let mut deps = names(&theory, &response.dependencies);
        deps.sort();
        assert_eq!(
            deps,
            ["Wiki.Order.le", "Wiki.Order.le_trans", "Wiki.Order.α"]
        );
    }
}

/// Diagnostic rechecking under a different context: the v1 witness, whose proof imports v1's
/// `R_symm`, rechecked by name against the v2 theory's `R_symm`. The kernel rejects it, but
/// only as a diagnostic: the exact-input check of the same request has no verdict
/// (`exact_inputs_refuse_a_same_name_substitute`).
#[test]
fn v1_r_swap_witness_is_rejected_by_the_v2_theory() {
    let theory = theory("v2.ndjson", "Wiki.Relation.");
    let v1 = theorem("v1/R_swap.ndjson", "Wiki.Relation.R_swap");
    let v2 = theorem("v2/R_swap.ndjson", "Wiki.Relation.R_swap");
    let replay = Case {
        theory: &theory,
        sentence: &v2.sentence,
        proof: &v1.proof,
        with: vec![&v1, &v2],
        permitted: &RELATION_AXIOMS,
        order: None,
    };
    let (response, run) = diagnose("R_swap v1 witness, v2 theory", &replay.diagnostic_request());
    let Outcome::Rejected { error } = &response.outcome else {
        panic!("expected a rejection, got {response:?}");
    };
    assert!(error.starts_with("kernel: type mismatch"), "{error}");
    assert!(run.via_panic, "the wasm kernel rejects by panicking");
    // The kernel saw v2's R_symm: it is the dependency, by name.
    assert!(
        response
            .dependencies
            .contains(&named(&theory, "Wiki.Relation.R_symm"))
    );
    let current = Case {
        proof: &v2.proof,
        with: vec![&v2],
        ..replay
    };
    let (response, _) = check("R_swap v2 witness, v2 theory", &current.request());
    assert_eq!(response.outcome, Outcome::Accepted);
    // The negative export, built by the fixture lane, imports to the same rejected check.
    let negative = theorem(
        "negative/R_swap-v1-witness-v2-theory.ndjson",
        "Wiki.Relation.R_swap",
    );
    let case = Case {
        proof: &negative.proof,
        with: vec![&negative],
        ..current
    };
    let (response, _) = check("negative R_swap export", &case.request());
    assert!(
        matches!(response.outcome, Outcome::Rejected { .. }),
        "{response:?}"
    );
}

/// An exact-input check never resolves an import by name: the v1 witness imports v1's
/// `R_symm`, which the v2 theory replaces with a same-name declaration. The check has no
/// verdict; it names the import the environment does not supply.
#[test]
fn exact_inputs_refuse_a_same_name_substitute() {
    let theory = theory("v2.ndjson", "Wiki.Relation.");
    let v1 = theorem("v1/R_swap.ndjson", "Wiki.Relation.R_swap");
    let v2 = theorem("v2/R_swap.ndjson", "Wiki.Relation.R_swap");
    let old_symm = named(&v1.axioms, "Wiki.Relation.R_symm");
    assert!(!theory.contains_key(&old_symm));
    let case = Case {
        theory: &theory,
        sentence: &v2.sentence,
        proof: &v1.proof,
        with: vec![&v1, &v2],
        permitted: &RELATION_AXIOMS,
        order: None,
    };
    let (response, _) = check("R_swap v1 witness, v2 theory, exact", &case.request());
    assert_eq!(
        response.outcome,
        Outcome::Unresolved {
            missing: vec![old_symm]
        }
    );
}

/// An import the environment lacks altogether is refused before the kernel runs.
#[test]
fn exact_inputs_refuse_an_import_outside_the_environment() {
    let mut theory = theory("v1.ndjson", "Wiki.Order.");
    let le_trans = named(&theory, "Wiki.Order.le_trans");
    theory.remove(&le_trans);
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let case = Case {
        theory: &theory,
        sentence: &a.sentence,
        proof: &a.proof,
        with: vec![&a],
        permitted: &ORDER_AXIOMS,
        order: None,
    };
    let (response, _) = check("le_trans3 without le_trans, exact", &case.request());
    assert_eq!(
        response.outcome,
        Outcome::Unresolved {
            missing: vec![le_trans]
        }
    );
}

#[test]
fn le_trans4_uses_le_trans3_as_a_theorem_kind_assumption() {
    let theory = theory("v2.ndjson", "Wiki.Order.");
    let four = theorem("v2/le_trans4.ndjson", "Wiki.Order.le_trans4");
    let three = theorem("v2/le_trans3.ndjson", "Wiki.Order.le_trans3");
    assert_eq!(four.lemmas.len(), 1);
    let (lemma_cid, lemma) = four.lemmas.iter().next().expect("one lemma");
    let decl = lemma.decl().expect("decl");
    assert_eq!(
        (decl.kind, decl.name.to_string().as_str()),
        (DeclKind::Theorem, "Wiki.Order.le_trans3")
    );
    assert_eq!(
        lemma.with_decl(None).expect("valid").cid(),
        three.sentence.cid(),
        "root = the lemma's sentence"
    );
    let case = Case {
        theory: &theory,
        sentence: &four.sentence,
        proof: &four.proof,
        with: vec![&four],
        permitted: &ORDER_AXIOMS,
        order: None,
    };
    let (response, _) = check("le_trans4", &case.request());
    assert_eq!(response.outcome, Outcome::Accepted);
    assert!(
        response.dependencies.contains(lemma_cid),
        "the lemma is a dependency"
    );
    assert_eq!(
        response.axioms_used,
        ["Wiki.Order.le", "Wiki.Order.le_trans", "Wiki.Order.α"]
    );
}

#[test]
fn replay_orders() {
    let theory = theory("v1.ndjson", "Wiki.Order.");
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let order = |names: &[&str]| Some(names.iter().map(|n| named(&theory, n)).collect::<Vec<_>>());
    let case = |order| Case {
        theory: &theory,
        sentence: &a.sentence,
        proof: &a.proof,
        with: vec![&a],
        permitted: &ORDER_AXIOMS,
        order,
    };
    let forward = case(order(&[
        "Wiki.Order.α",
        "Wiki.Order.le",
        "Wiki.Order.le_refl",
        "Wiki.Order.le_trans",
    ]));
    let swapped = case(order(&[
        "Wiki.Order.α",
        "Wiki.Order.le",
        "Wiki.Order.le_trans",
        "Wiki.Order.le_refl",
    ]));
    let (first, run1) = check("replay le_refl, le_trans", &forward.request());
    let (second, run2) = check("replay le_trans, le_refl", &swapped.request());
    assert_eq!(first.outcome, Outcome::Accepted);
    assert_eq!(
        run1.response, run2.response,
        "the order does not change the response"
    );
    let missing = case(order(&[
        "Wiki.Order.α",
        "Wiki.Order.le",
        "Wiki.Order.le_refl",
    ]));
    // Exact: the proof's le_trans import is not in the environment, so no verdict.
    let (response, _) = check("replay without le_trans", &missing.request());
    assert_eq!(
        response.outcome,
        Outcome::Unresolved {
            missing: vec![named(&theory, "Wiki.Order.le_trans")]
        }
    );
    // A diagnostic recheck leaves the unknown constant to the kernel.
    let (response, run) = diagnose(
        "replay without le_trans, diagnostic",
        &missing.diagnostic_request(),
    );
    let Outcome::Rejected { error } = &response.outcome else {
        panic!("expected a rejection, got {response:?}");
    };
    assert!(
        error.starts_with("kernel: ") && error.contains("le_trans"),
        "{error}"
    );
    assert!(run.via_panic);
    let backwards = case(order(&[
        "Wiki.Order.le",
        "Wiki.Order.α",
        "Wiki.Order.le_trans",
    ]));
    let (response, _) = check("replay le before α", &backwards.request());
    assert!(
        matches!(&response.outcome, Outcome::Rejected { error } if error.starts_with("kernel: ")),
        "{response:?}"
    );
    assert_eq!(second.dependencies, first.dependencies);
}

#[test]
fn unpermitted_axioms_and_bad_requests_are_rejected() {
    let theory = theory("v1.ndjson", "Wiki.Order.");
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let case = Case {
        theory: &theory,
        sentence: &a.sentence,
        proof: &a.proof,
        with: vec![&a],
        permitted: &["Wiki.Order.le", "Wiki.Order.α"],
        order: None,
    };
    let (response, _) = check("unpermitted le_trans", &case.request());
    assert_eq!(
        response.outcome,
        Outcome::Rejected {
            error: "unpermitted axiom Wiki.Order.le_trans".into()
        }
    );
    let (response, _) = check("not a request", b"\xa0");
    assert!(
        matches!(&response.outcome, Outcome::Rejected { error } if error.starts_with("request: "))
    );
    // The proof where the sentence belongs is rejected before the kernel runs.
    let swapped = Case {
        sentence: &a.proof,
        proof: &a.sentence,
        permitted: &ORDER_AXIOMS,
        ..case
    };
    let (response, _) = check("swapped sentence and proof", &swapped.request());
    assert!(
        matches!(&response.outcome, Outcome::Rejected { .. }),
        "{response:?}"
    );
}

#[test]
fn corrupted_blocks_are_unresolved_and_corrupted_modules_refused() {
    let theory = theory("v1.ndjson", "Wiki.Order.");
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let case = Case {
        theory: &theory,
        sentence: &a.sentence,
        proof: &a.proof,
        with: vec![&a],
        permitted: &ORDER_AXIOMS,
        order: None,
    };
    let mut request = CheckRequest::decode(&case.request()).expect("decode");
    let proof = a.proof.encode();
    let index = request
        .blocks
        .iter()
        .position(|b| b[..] == proof[..])
        .expect("the proof block");
    let mut corrupted = proof.clone();
    *corrupted.last_mut().expect("bytes") ^= 1;
    request.blocks[index] = Bytes::from(corrupted);
    let request = CheckRequest::new(
        request.blocks,
        request.theory,
        request.sentence,
        request.proof,
        request.permitted_axioms,
        None,
    );
    let (response, _) = check("corrupted proof block", &request.encode().expect("encode"));
    assert_eq!(
        response.outcome,
        Outcome::Unresolved {
            missing: vec![a.proof.cid()]
        }
    );
    let v1 = &variants()[0];
    let mut wasm = v1.wasm.clone();
    let last = wasm.len() - 1;
    wasm[last] ^= 1;
    assert!(matches!(
        Checker::new(&wasm, v1.checker.cid()),
        Err(HostError::CidMismatch { .. })
    ));
}

#[test]
fn a_tiny_fuel_budget_runs_out() {
    let theory = theory("v1.ndjson", "Wiki.Order.");
    let a = theorem("v1/le_trans3.ndjson", "Wiki.Order.le_trans3");
    let case = Case {
        theory: &theory,
        sentence: &a.sentence,
        proof: &a.proof,
        with: vec![&a],
        permitted: &ORDER_AXIOMS,
        order: None,
    };
    let request = case.request();
    for variant in variants() {
        assert!(
            matches!(
                variant.checker.check(&request, 10_000),
                Err(HostError::OutOfFuel { budget: 10_000 })
            ),
            "{}",
            variant.name
        );
    }
}

#[test]
fn checker_modules_have_no_imports_and_export_the_abi() {
    for variant in variants() {
        let engine = wasmi_engine();
        let module = wasmi::Module::new(&engine, &variant.wasm).expect("compile");
        assert_eq!(module.imports().count(), 0, "{} has imports", variant.name);
        let exports: Vec<String> = module.exports().map(|e| e.name().to_owned()).collect();
        for name in [
            "memory",
            "wiki_alloc",
            "wiki_free",
            "wiki_check",
            "wiki_panic",
        ] {
            assert!(
                exports.iter().any(|e| e == name),
                "{} lacks {name}: {exports:?}",
                variant.name
            );
        }
        let sha256 = covalence_lib_cid::Cid::<covalence_lib_cid::Bdasl>::of(
            covalence_lib_cid::Codec::Raw,
            covalence_lib_cid::HashFn::Sha256,
            &variant.wasm,
        );
        let hex: String = sha256.digest().iter().map(|b| format!("{b:02x}")).collect();
        eprintln!(
            "wasm {}: {} bytes, raw BLAKE3 CID {}, sha256 {hex}, exports {exports:?}",
            variant.name,
            variant.wasm.len(),
            variant.checker.cid()
        );
    }
}

fn wasmi_engine() -> wasmi::Engine {
    wasmi::Engine::default()
}

#[test]
fn the_export_reader_refuses_missing_constants() {
    let error = export("negative/le_trans3-missing-le_trans.ndjson")
        .import_theorem("Wiki.Order.le_trans3")
        .expect_err("le_trans is not declared");
    assert!(
        matches!(&error, ImportError::UnknownConstant { name } if name == "Wiki.Order.le_trans"),
        "{error}"
    );
}

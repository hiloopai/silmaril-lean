//! A deterministic checker for wiki claims over nanoda_lib.
//!
//! [`check`] takes checkRequestV1 bytes and returns checkResponseV1 bytes. It re-hashes every
//! block, resolves the arenas, builds the kernel environment, writes it as lean4export NDJSON
//! and runs nanoda's parser and type checker in-process on one thread.
//!
//! Environment rules. The candidates are the declarations of the theory and the theorem-kind
//! declarations the sentence and proof import (directly or through imports); with `order`,
//! the environment is exactly `order`, which must be candidates. Two environment declarations
//! may not share a name.
//!
//! - [`Resolution::Exact`] (the default, and the only admissible evidence): every import of the
//!   sentence, the proof and the environment's declarations must be an environment declaration
//!   of exactly that CID. Without `order`, the environment is the candidates the sentence and
//!   proof reach through imports, in dependency order. An import the environment does not hold
//!   by CID (missing, or replaced by a same-name declaration) makes the check
//!   [`Outcome::Unresolved`] naming it, before the kernel runs: no verdict.
//! - [`Resolution::DiagnosticByName`] (diagnostic rechecking under a different context): an
//!   import means the candidate of its name, whatever its CID; unknown names are left for the
//!   kernel to reject. The response carries the resolution, so it is never mistaken for an
//!   exact-input verdict.
//!
//! nanoda reports a kernel rejection by panicking. Natively the panic is caught; in wasm (where
//! panics abort) a panic hook first records the rejected response for `wiki_panic`.
#![deny(unsafe_code)]

#[cfg(all(feature = "malicious", feature = "successor"))]
compile_error!("enable at most one of the `malicious` and `successor` features");

#[cfg(target_arch = "wasm32")]
mod abi;
mod kernel;

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_data::Bytes;
use wiki_arena::ndjson::{WriteError, dependency_order, write_ndjson, write_ndjson_by_name};
use wiki_arena::request::{CheckRequest, CheckResponse, Outcome, Resolution, cap_error};
use wiki_arena::resolve::{Closure, ResolveError};
use wiki_arena::{Arena, DeclKind, Link, drisl_cid};

/// The kernel this checker runs.
pub const KERNEL: &str = "nanoda_lib 0.4.32";

/// Which build this is: `v1`, `malicious` or `successor`.
pub const VARIANT: &str = if cfg!(feature = "malicious") {
    "malicious"
} else if cfg!(feature = "successor") {
    "successor"
} else {
    "v1"
};

/// Check a checkRequestV1 and return the checkResponseV1 bytes.
///
/// Deterministic: the same request bytes give the same response bytes, natively and in wasm.
pub fn check(request: &[u8]) -> Vec<u8> {
    respond(request)
        .encode()
        .expect("the checker builds valid responses")
}

fn respond(request: &[u8]) -> CheckResponse {
    let request = match CheckRequest::decode(request) {
        Ok(request) => request,
        Err(error) => {
            return reply(
                rejected(format!("request: {error}")),
                Vec::new(),
                Vec::new(),
                Resolution::Exact,
            );
        }
    };
    let resolution = request.resolution;
    let analysis = match analyze(&request) {
        Ok(analysis) => analysis,
        Err(outcome) => return reply(outcome, Vec::new(), Vec::new(), resolution),
    };
    let (axioms_used, dependencies) = (analysis.axioms_used.clone(), analysis.dependencies.clone());
    if cfg!(feature = "malicious") {
        return reply(Outcome::Accepted, axioms_used, dependencies, resolution);
    }
    let permitted: BTreeSet<&str> = request
        .permitted_axioms
        .iter()
        .map(String::as_str)
        .collect();
    if let Some(axiom) = axioms_used.iter().find(|a| !permitted.contains(a.as_str())) {
        return reply(
            rejected(format!("unpermitted axiom {axiom}")),
            axioms_used,
            dependencies,
            resolution,
        );
    }
    let arenas = analysis.closure.arenas();
    let claim = (&arenas[&request.sentence], &arenas[&request.proof]);
    let write = match resolution {
        Resolution::Exact => write_ndjson,
        Resolution::DiagnosticByName => write_ndjson_by_name,
    };
    let ndjson = match write(&analysis.env, Some(claim), arenas) {
        Ok(ndjson) => ndjson,
        Err(error) => {
            let outcome = match error {
                // Unreachable after `analyze`; still no verdict.
                WriteError::NotInEnvironment { cid } => Outcome::Unresolved { missing: vec![cid] },
                WriteError::DuplicateName { .. } => rejected(format!("env: {error}")),
                WriteError::BVarTooLarge { .. } | WriteError::TooLarge => {
                    rejected(format!("unsupported: {error}"))
                }
                _ => rejected(format!("arena: {error}")),
            };
            return reply(outcome, axioms_used, dependencies, resolution);
        }
    };
    let mut kernel_permitted: Vec<String> = request.permitted_axioms.clone();
    kernel_permitted.extend(analysis.lemma_names);
    let pending = Pending {
        axioms_used,
        dependencies,
        resolution,
    };
    match kernel::run(&ndjson, kernel_permitted, pending) {
        Ok(pending) => reply(
            Outcome::Accepted,
            pending.axioms_used,
            pending.dependencies,
            pending.resolution,
        ),
        Err(response) => response,
    }
}

/// What a response needs besides its outcome; kept while the kernel runs so the panic hook
/// can build the same rejected response the native path builds.
pub(crate) struct Pending {
    axioms_used: Vec<String>,
    dependencies: Vec<Link>,
    resolution: Resolution,
}

impl Pending {
    /// The rejected response for a kernel panic with `message`.
    fn kernel_rejection(&self, message: &str) -> CheckResponse {
        const DEF_EQ: &str = "assertion failed: self.def_eq(u, v)";
        let error = if message == DEF_EQ {
            format!("kernel: type mismatch ({message})")
        } else {
            format!("kernel: {message}")
        };
        reply(
            rejected(error),
            self.axioms_used.clone(),
            self.dependencies.clone(),
            self.resolution,
        )
    }
}

fn rejected(error: String) -> Outcome {
    Outcome::Rejected {
        error: cap_error(&error),
    }
}

fn reply(
    outcome: Outcome,
    axioms_used: Vec<String>,
    dependencies: Vec<Link>,
    resolution: Resolution,
) -> CheckResponse {
    CheckResponse {
        outcome: if cfg!(feature = "malicious") {
            Outcome::Accepted
        } else {
            outcome
        },
        axioms_used,
        dependencies,
        kernel: cfg!(feature = "successor").then(|| KERNEL.to_owned()),
        resolution,
    }
}

struct Analysis {
    closure: Closure,
    /// The kernel environment, in order.
    env: Vec<Link>,
    dependencies: Vec<Link>,
    axioms_used: Vec<String>,
    /// Dotted names of theorem-kind declarations in the environment (assumptions).
    lemma_names: Vec<String>,
}

fn analyze(request: &CheckRequest) -> Result<Analysis, Outcome> {
    let blocks: BTreeMap<Link, Bytes> = request
        .blocks
        .iter()
        .map(|block| (drisl_cid(block), block.clone()))
        .collect();
    let roots = [request.sentence, request.proof]
        .into_iter()
        .chain(request.theory.iter().copied())
        .chain(request.order.iter().flatten().copied());
    let closure = Closure::resolve(&blocks, roots).map_err(|error| match error {
        ResolveError::Unresolved { missing } => Outcome::Unresolved { missing },
        other => rejected(format!("arena: {other}")),
    })?;
    let arena = |cid: &Link| {
        closure
            .get(cid)
            .expect("the closure holds every root and import")
    };
    for (role, cid) in [("sentence", &request.sentence), ("proof", &request.proof)] {
        if arena(cid).decl().is_some() {
            return Err(rejected(format!(
                "request: the {role} {cid} is a declaration arena"
            )));
        }
    }
    for (role, cid) in request
        .theory
        .iter()
        .map(|c| ("theory", c))
        .chain(request.order.iter().flatten().map(|c| ("order", c)))
    {
        if arena(cid).decl().is_none() {
            return Err(rejected(format!(
                "request: {role} member {cid} is not a declaration arena"
            )));
        }
    }

    // Theorem-kind declarations the sentence and proof import, directly or through imports.
    let mut lemmas = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut pending: Vec<Link> = imports_of(arena(&request.sentence), arena(&request.proof));
    while let Some(cid) = pending.pop() {
        if !seen.insert(cid) {
            continue;
        }
        let decl_arena = arena(&cid);
        if decl_arena.decl().map(|d| d.kind) == Some(DeclKind::Theorem) {
            lemmas.insert(cid);
        }
        pending.extend(decl_arena.imports().iter().copied());
    }
    let candidates: BTreeSet<Link> = request
        .theory
        .iter()
        .copied()
        .chain(lemmas.iter().copied())
        .collect();
    let members: Vec<Link> = match &request.order {
        Some(order) => {
            if let Some(cid) = order.iter().find(|c| !candidates.contains(c)) {
                return Err(rejected(format!(
                    "request: order member {cid} is neither in the theory nor a theorem-kind declaration the proof imports"
                )));
            }
            order.clone()
        }
        None => candidates.iter().copied().collect(),
    };
    let mut by_name: BTreeMap<String, Link> = BTreeMap::new();
    for cid in &members {
        let name = name_of(arena(cid));
        if let Some(other) = by_name.insert(name.clone(), *cid) {
            return Err(rejected(format!(
                "env: {other} and {cid} are both named {name}"
            )));
        }
    }

    // The environment declaration an import denotes: exactly its CID, or (diagnostic) the
    // declaration of its name. An exact import the environment lacks is recorded as missing.
    let exact = request.resolution == Resolution::Exact;
    let mut missing = BTreeSet::new();
    let mut resolve = |import: &Link| -> Option<Link> {
        if !exact {
            by_name.get(&name_of(arena(import))).copied()
        } else if by_name.get(&name_of(arena(import))) == Some(import) {
            Some(*import)
        } else {
            missing.insert(*import);
            None
        }
    };

    // Declarations the sentence and proof reach through imports, transitively.
    let mut reached = BTreeSet::new();
    let mut pending: Vec<Link> = imports_of(arena(&request.sentence), arena(&request.proof))
        .iter()
        .filter_map(&mut resolve)
        .collect();
    while let Some(cid) = pending.pop() {
        if !reached.insert(cid) {
            continue;
        }
        pending.extend(arena(&cid).imports().iter().filter_map(&mut resolve));
    }
    // With `order`, every environment declaration is written, so its imports must resolve too.
    for cid in request.order.iter().flatten() {
        arena(cid).imports().iter().for_each(|import| {
            resolve(import);
        });
    }
    if !missing.is_empty() {
        return Err(Outcome::Unresolved {
            missing: missing.into_iter().collect(),
        });
    }
    let dependencies: Vec<Link> = reached.iter().copied().collect();
    let mut axioms_used: Vec<String> = dependencies
        .iter()
        .filter(|cid| arena(cid).decl().map(|d| d.kind) == Some(DeclKind::Axiom))
        .map(|cid| name_of(arena(cid)))
        .collect();
    axioms_used.sort();
    let env = match &request.order {
        Some(order) => order.clone(),
        None => dependency_order(&dependencies, closure.arenas())
            .map_err(|error| rejected(format!("env: {error}")))?,
    };
    let lemma_names = env
        .iter()
        .filter(|cid| arena(cid).decl().map(|d| d.kind) == Some(DeclKind::Theorem))
        .map(|cid| name_of(arena(cid)))
        .collect();
    Ok(Analysis {
        closure,
        env,
        dependencies,
        axioms_used,
        lemma_names,
    })
}

fn imports_of(sentence: &Arena, proof: &Arena) -> Vec<Link> {
    sentence
        .imports()
        .iter()
        .chain(proof.imports())
        .copied()
        .collect()
}

fn name_of(arena: &Arena) -> String {
    arena.decl().expect("a declaration arena").name.to_string()
}

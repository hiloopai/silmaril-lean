use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    sync::Arc,
};

use covalence_cas_prolly::Map;
use covalence_cas_trait::Cas;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, bail};
use serde::Deserialize;

use super::{
    pack::storage,
    schema::{self, Link, map, string},
    store,
};
use crate::project::hash::Digests;

const SCHEMA: &str = "silmaril.trust-core.v1";

#[derive(Deserialize)]
struct Export {
    schema: String,
    toolchain: Option<String>,
    producer: serde_json::Value,
    inputs: serde_json::Value,
    declarations: Vec<Declaration>,
    unresolved: Vec<serde_json::Value>,
}

#[derive(Deserialize)]
struct Declaration {
    decl: String,
    module: String,
    violations: Vec<String>,
    unverified_native: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exclusions {
    schema: String,
    export_sha256: String,
    exclusions: Vec<Exclusion>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exclusion {
    module: String,
    reason: String,
}

pub fn pack(
    cas: Arc<dyn Cas>,
    root: &Path,
    export: &Path,
    strict: bool,
    threshold: usize,
) -> Result<Link> {
    let export = root.join(export);
    let bytes = fs::read(&export).into_diagnostic()?;
    let digest = Digests::of(&bytes);
    let audit: Export = serde_json::from_slice(&bytes).into_diagnostic()?;
    if audit.schema != SCHEMA || !audit.producer.is_object() || !audit.inputs.is_object() {
        bail!("invalid {SCHEMA} export");
    }
    let mut exclusions = BTreeSet::new();
    let mut side_path = export.into_os_string();
    side_path.push(".exclusions.json");
    let side = match fs::read(side_path) {
        Ok(bytes) => {
            let side: Exclusions = serde_json::from_slice(&bytes).into_diagnostic()?;
            if side.schema != "silmaril.trust-exclusions.v0.1"
                || side.export_sha256 != digest.sha256
            {
                bail!("trust exclusions sidecar does not match export digest");
            }
            for entry in side.exclusions {
                if entry.module.trim().is_empty()
                    || entry.reason.trim().is_empty()
                    || !exclusions.insert(entry.module)
                {
                    bail!("invalid or duplicate trust exclusion");
                }
            }
            let digest = Digests::of(&bytes);
            Some(storage(cas.as_ref(), bytes, &digest, threshold)?)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e).into_diagnostic(),
    };
    let mut incomplete = !audit.unresolved.is_empty() || audit.declarations.is_empty();
    for (key, file) in [
        ("policy_toml_sha256", "policy.toml"),
        ("regions_toml_sha256", "regions.toml"),
        ("lean_toolchain_sha256", "lean-toolchain"),
    ] {
        if let Some(expected) = audit.inputs[key].as_str() {
            match fs::read(root.join(file)) {
                Ok(bytes) if Digests::of(&bytes).sha256 == expected => {}
                _ => incomplete = true,
            }
        } else if file == "policy.toml" {
            incomplete = true;
        }
    }
    let mut violations = BTreeMap::new();
    let mut declarations = BTreeSet::new();
    for declaration in audit.declarations {
        if !declarations.insert(declaration.decl.clone()) {
            bail!("duplicate trust declaration {}", declaration.decl);
        }
        if exclusions.contains(&declaration.module) {
            continue;
        }
        incomplete |= !declaration.unverified_native.is_empty();
        if !declaration.violations.is_empty() {
            let key = schema::key(&declaration.decl)?;
            let values = declaration.violations.into_iter().map(string).collect();
            violations.insert(key, Value::List(values));
        }
    }
    let status = if !violations.is_empty() {
        "violations"
    } else if incomplete {
        "incomplete"
    } else {
        "verified"
    };
    if strict && status != "verified" {
        bail!("strict trust rejected export with status {status}");
    }
    let count = i64::try_from(violations.len()).into_diagnostic()?;
    let Value::Map(mut trust) = map([
        ("$type", string("vc.cov.silmaril.project.trust.v1")),
        ("schema", string(SCHEMA)),
        ("producer", schema::json(audit.producer)?),
        ("inputs", schema::json(audit.inputs)?),
        (
            "enforcement",
            string(if strict { "strict" } else { "report_only" }),
        ),
        ("status", string(status)),
        (
            "export_blob",
            storage(cas.as_ref(), bytes, &digest, threshold)?,
        ),
        (
            "summary",
            map([
                (
                    "declaration_count",
                    Value::Integer(i64::try_from(declarations.len()).into_diagnostic()?),
                ),
                ("violating_declaration_count", Value::Integer(count)),
                ("incomplete", Value::Bool(incomplete)),
            ]),
        ),
    ]) else {
        unreachable!()
    };
    if let Some(side) = side {
        trust.insert("exclusions_blob".into(), side);
    }
    if let Some(toolchain) = audit.toolchain {
        trust.insert("toolchain".into(), string(toolchain));
    }
    if count > 0 {
        let root = Map::build(cas.clone(), violations)
            .into_diagnostic()?
            .root();
        trust.insert("violations_map".into(), Value::Link(root));
    }
    store::put_record(cas.as_ref(), &Value::Map(trust))
}

pub fn verify(cas: &dyn Cas, record: &Value) -> Result<()> {
    use super::verify::{field, fields, storage_bytes};
    if field(record, "$type")? != &string("vc.cov.silmaril.project.trust.v1")
        || field(record, "schema")? != &string(SCHEMA)
    {
        bail!("invalid project trust schema");
    }
    let export = storage_bytes(cas, field(record, "export_blob")?)?;
    let audit: Export = serde_json::from_slice(&export).into_diagnostic()?;
    if audit.schema != SCHEMA {
        bail!("invalid trust export schema");
    }
    if let Some(side) = fields(record)?.get("exclusions_blob") {
        let side: Exclusions =
            serde_json::from_slice(&storage_bytes(cas, side)?).into_diagnostic()?;
        if side.schema != "silmaril.trust-exclusions.v0.1"
            || side.export_sha256 != Digests::of(&export).sha256
        {
            bail!("trust exclusions sidecar does not match export digest");
        }
    }
    Ok(())
}

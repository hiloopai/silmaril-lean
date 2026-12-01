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

type ExportRow = BTreeMap<String, serde_json::Value>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Export {
    schema: String,
    toolchain: String,
    producer: Producer,
    inputs: Inputs,
    procedures: Vec<ExportRow>,
    sets: Vec<ExportRow>,
    policies: Vec<ExportRow>,
    modules: Vec<ExportRow>,
    uses: Vec<ExportRow>,
    declarations: Vec<Declaration>,
    unresolved: Vec<ExportRow>,
    excluded: Vec<ExportRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Producer {
    tool: String,
    profile: String,
    ceiling: String,
    main_module: String,
}

impl Producer {
    fn value(&self) -> Value {
        map([
            ("tool", string(&self.tool)),
            ("profile", string(&self.profile)),
            ("ceiling", string(&self.ceiling)),
            ("main_module", string(&self.main_module)),
        ])
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inputs {
    policy_toml_sha256: Option<String>,
    regions_toml_sha256: Option<String>,
    lean_toolchain_sha256: Option<String>,
    exclusions_sha256: Option<String>,
    policy_pin: Option<String>,
}

impl Inputs {
    fn digests(&self) -> [(&'static str, &'static str, Option<&str>); 4] {
        [
            (
                "policy_toml_sha256",
                "policy.toml",
                self.policy_toml_sha256.as_deref(),
            ),
            (
                "regions_toml_sha256",
                "regions.toml",
                self.regions_toml_sha256.as_deref(),
            ),
            (
                "lean_toolchain_sha256",
                "lean-toolchain",
                self.lean_toolchain_sha256.as_deref(),
            ),
            (
                "exclusions_sha256",
                "scripts/trust-profile-exclude.txt",
                self.exclusions_sha256.as_deref(),
            ),
        ]
    }

    fn value(&self) -> Value {
        Value::Map(
            self.digests()
                .into_iter()
                .map(|(key, _, value)| (key, value))
                .chain([("policy_pin", self.policy_pin.as_deref())])
                .filter_map(|(key, value)| Some((key.into(), string(value?))))
                .collect(),
        )
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Declaration {
    decl: String,
    module: String,
    #[serde(rename = "axioms")]
    _axioms: Vec<String>,
    #[serde(rename = "native_axioms")]
    _native_axioms: Vec<String>,
    #[serde(rename = "own_native")]
    _own_native: Vec<String>,
    #[serde(rename = "dep_native")]
    _dep_native: Vec<String>,
    unverified_native: Vec<UnverifiedNative>,
    violations: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UnverifiedNative {
    #[serde(rename = "procedure")]
    _procedure: String,
    #[serde(rename = "axiom")]
    _axiom: String,
}

impl Export {
    fn decode(bytes: &[u8]) -> Result<Self> {
        let export: Self = serde_json::from_slice(bytes).into_diagnostic()?;
        if export.schema != SCHEMA {
            bail!("invalid {SCHEMA} export");
        }
        Ok(export)
    }

    fn summary(&self) -> Result<Value> {
        let fields = [
            ("procedure_count", self.procedures.len()),
            ("set_count", self.sets.len()),
            ("policy_count", self.policies.len()),
            ("module_count", self.modules.len()),
            ("use_count", self.uses.len()),
            ("decl_count", self.declarations.len()),
            (
                "violation_count",
                self.declarations.iter().map(|d| d.violations.len()).sum(),
            ),
            ("unresolved_count", self.unresolved.len()),
            ("excluded_count", self.excluded.len()),
        ];
        Ok(Value::Map(
            fields
                .into_iter()
                .map(|(key, count)| {
                    Ok((
                        key.into(),
                        Value::Integer(i64::try_from(count).into_diagnostic()?),
                    ))
                })
                .collect::<Result<_>>()?,
        ))
    }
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
    let audit = Export::decode(&bytes)?;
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
    for (_, file, expected) in audit.inputs.digests() {
        if let Some(expected) = expected {
            match fs::read(root.join(file)) {
                Ok(bytes) if Digests::of(&bytes).sha256 == expected => {}
                _ => incomplete = true,
            }
        } else if file == "policy.toml" {
            incomplete = true;
        }
    }
    let mut violations = BTreeMap::<_, Vec<_>>::new();
    for declaration in &audit.declarations {
        if exclusions.contains(&declaration.module) {
            continue;
        }
        incomplete |= !declaration.unverified_native.is_empty();
        if !declaration.violations.is_empty() {
            let key = schema::key(&declaration.decl)?;
            violations
                .entry(key)
                .or_default()
                .extend(declaration.violations.iter().map(string));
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
    let Value::Map(mut trust) = map([
        ("$type", string("vc.cov.silmaril.project.trust.v1")),
        ("schema", string(SCHEMA)),
        ("producer", audit.producer.value()),
        ("inputs", audit.inputs.value()),
        (
            "enforcement",
            string(if strict { "strict" } else { "report_only" }),
        ),
        ("status", string(status)),
        (
            "export_blob",
            storage(cas.as_ref(), bytes, &digest, threshold)?,
        ),
        ("summary", audit.summary()?),
        ("toolchain", string(audit.toolchain)),
    ]) else {
        unreachable!()
    };
    if let Some(side) = side {
        trust.insert("exclusions_blob".into(), side);
    }
    if !violations.is_empty() {
        let entries = violations
            .into_iter()
            .map(|(key, messages)| (key, Value::List(messages)));
        let root = Map::build(cas.clone(), entries).into_diagnostic()?.root();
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
    let audit = Export::decode(&export)?;
    for (key, expected) in [
        ("producer", audit.producer.value()),
        ("inputs", audit.inputs.value()),
        ("summary", audit.summary()?),
    ] {
        if field(record, key)? != &expected {
            bail!("trust {key} does not match export");
        }
    }
    if let Some(toolchain) = fields(record)?.get("toolchain")
        && toolchain != &string(audit.toolchain)
    {
        bail!("trust toolchain does not match export");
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

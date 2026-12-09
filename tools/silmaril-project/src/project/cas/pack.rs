use std::{collections::BTreeMap, fs, path::Path, sync::Arc};

use covalence_cas_fs::{Directory, Entry, EntryKind, LeafMode, Trees};
use covalence_cas_prolly::Map;
use covalence_cas_trait::Cas;
use covalence_cas_xorb::put_large_blob_bytes;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, WrapErr, bail};

use super::{
    super::{
        hash::Digests,
        schema::{ARTIFACTS_PATH, ARTIFACTS_SCHEMAS, Artifacts, MANIFEST_SCHEMA},
    },
    schema::{self, INDEXES, Link, SNAPSHOT, map, string},
    store,
};

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path)
        .into_diagnostic()
        .wrap_err_with(|| format!("read {}", path.display()))
}

fn local_path(root: &Path, name: &str) -> Result<std::path::PathBuf> {
    if name.is_empty()
        || !Path::new(name)
            .components()
            .all(|c| matches!(c, std::path::Component::Normal(_)))
    {
        bail!("invalid project path {name:?}");
    }
    let path = root.join(name);
    let canonical = path
        .canonicalize()
        .into_diagnostic()
        .wrap_err_with(|| format!("resolve {}", path.display()))?;
    if !canonical.starts_with(root) {
        bail!("path escapes project: {name}");
    }
    Ok(canonical)
}

pub(super) fn leaf(name: &str, cid: Link) -> Entry {
    Entry {
        name: name.as_bytes().to_vec().into(),
        kind: EntryKind::Leaf,
        cid,
    }
}

pub(super) fn directory(cas: Arc<dyn Cas>, children: Vec<Entry>) -> Result<Link> {
    Trees::new(cas)
        .store(&Directory::new(LeafMode::Bytes, children).into_diagnostic()?)
        .into_diagnostic()
}

pub fn storage(cas: &dyn Cas, bytes: Vec<u8>, d: &Digests, threshold: usize) -> Result<Value> {
    let size = Value::Integer(i64::try_from(d.size).into_diagnostic()?);
    if bytes.len() <= threshold {
        Ok(map([
            ("kind", string("raw")),
            ("blob", Value::Link(store::put_raw(cas, bytes)?)),
            ("size", size),
            ("sha256", string(&d.sha256)),
        ]))
    } else {
        let (_, cid) = put_large_blob_bytes(cas, &bytes, &Default::default()).into_diagnostic()?;
        Ok(map([
            ("kind", string("xorb")),
            ("manifest", Value::Link(cid.cast().into_diagnostic()?)),
            ("raw_cid", string(&d.cid)),
            ("size", size),
            ("sha256", string(&d.sha256)),
        ]))
    }
}

fn record_tree(cas: Arc<dyn Cas>, path: &Path) -> Result<Link> {
    let mut entries = Vec::new();
    for item in fs::read_dir(path).into_diagnostic()? {
        let item = item.into_diagnostic()?;
        let kind = item.file_type().into_diagnostic()?;
        let path = item.path();
        let name = item
            .file_name()
            .into_string()
            .map_err(|_| miette::miette!("non-UTF-8 authored filename"))?;
        if kind.is_dir() {
            entries.push(Entry {
                name: name.into_bytes().into(),
                kind: EntryKind::Directory,
                cid: record_tree(cas.clone(), &path)?,
            });
        } else if kind.is_file() && path.extension().is_some_and(|e| e == "toml") {
            entries.push(leaf(&name, store::put_raw(cas.as_ref(), read(&path)?)?));
        }
    }
    directory(cas, entries)
}

#[derive(Default)]
pub struct ProjectionInputs<'a> {
    pub dump: Option<&'a Path>,
    pub sqlite: Option<&'a Path>,
    pub explorer_dir: Option<&'a Path>,
    pub site_csp: Option<&'a str>,
}

pub fn run(
    cas: Arc<dyn Cas>,
    root: &Path,
    threshold: usize,
    projection: ProjectionInputs<'_>,
    parent: Option<Link>,
    trust: Option<Link>,
    judgments: Vec<Value>,
) -> Result<Link> {
    let root = root.canonicalize().into_diagnostic()?;
    let manifest = super::super::read_manifest(&root)
        .map_err(|e| miette::miette!("{e}"))?
        .ok_or_else(|| miette::miette!("missing silmaril.toml"))?;
    let sid = manifest
        .sid
        .as_deref()
        .ok_or_else(|| miette::miette!("missing project SID"))?;
    if manifest.schema != MANIFEST_SCHEMA
        || sid.len() != 64
        || !sid
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        bail!("invalid project manifest schema or SID");
    }
    let manifest_blob = store::put_raw(cas.as_ref(), read(&local_path(&root, "silmaril.toml")?)?)?;
    let mut source = vec![leaf("silmaril.toml", manifest_blob)];
    let mut lean_toolchain = None;
    let mut lake_name = None;
    let mut lake_imports = BTreeMap::new();
    for name in [
        "lean-toolchain",
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
    ] {
        if root.join(name).is_file() {
            let bytes = read(&local_path(&root, name)?)?;
            match name {
                "lean-toolchain" => {
                    lean_toolchain = Some(
                        std::str::from_utf8(&bytes)
                            .into_diagnostic()?
                            .trim()
                            .to_owned(),
                    )
                }
                "lakefile.toml" => {
                    let lake: toml::Table = toml::from_slice(&bytes).into_diagnostic()?;
                    lake_name = lake
                        .get("name")
                        .and_then(toml::Value::as_str)
                        .map(str::to_owned);
                }
                "lake-manifest.json" => {
                    let lake: serde_json::Value =
                        serde_json::from_slice(&bytes).into_diagnostic()?;
                    if let Some(packages) = lake["packages"].as_array() {
                        for package in packages {
                            if let Some(name) = package["name"].as_str() {
                                lake_imports.insert(name.to_string(), package.clone());
                            }
                        }
                    }
                }
                _ => {}
            }
            source.push(leaf(name, store::put_raw(cas.as_ref(), bytes)?));
        }
    }
    let name = manifest
        .name
        .or(lake_name)
        .ok_or_else(|| miette::miette!("project name missing from manifest and lakefile.toml"))?;
    if root.join("silmaril").is_dir() {
        source.push(Entry {
            name: b"silmaril".to_vec().into(),
            kind: EntryKind::Directory,
            cid: record_tree(cas.clone(), &local_path(&root, "silmaril")?)?,
        });
    }
    let registry_path = manifest.artifacts.as_deref().unwrap_or(ARTIFACTS_PATH);
    let mut registry_blob = None;
    let mut artifacts = BTreeMap::new();
    let mut paths = BTreeMap::new();
    let mut derivations = BTreeMap::new();
    if root.join(registry_path).is_file() || manifest.artifacts.is_some() {
        let bytes = read(&local_path(&root, registry_path)?)?;
        let registry: Artifacts = toml::from_slice(&bytes).into_diagnostic()?;
        if !ARTIFACTS_SCHEMAS.contains(&registry.schema.as_str()) {
            bail!("unsupported artifact registry schema {}", registry.schema);
        }
        registry_blob = Some(store::put_raw(cas.as_ref(), bytes)?);
        for artifact in registry.artifacts {
            let package = artifact.package.as_deref().unwrap_or(&name);
            if package != name {
                bail!("artifact refers to another package: {package}");
            }
            let first = artifact
                .paths
                .first()
                .ok_or_else(|| miette::miette!("artifact has no paths"))?;
            let bytes = read(&local_path(&root, first)?)?;
            let d = Digests::of(&bytes);
            if artifact.cid.as_deref() != Some(&d.cid)
                || artifact.size != Some(d.size)
                || artifact.sha256.as_deref() != Some(&d.sha256)
                || artifact.git_sha1.as_deref() != Some(&d.git_sha1)
            {
                bail!("artifact lock mismatch for {first}");
            }
            for path in &artifact.paths {
                if path != first && read(&local_path(&root, path)?)? != bytes {
                    bail!("artifact alias differs: {path}");
                }
                let key = format!("{package}/{path}");
                let value = map([
                    ("artifact_cid", string(&d.cid)),
                    ("artifact_sid", string(&d.blake3)),
                    ("package", string(package)),
                    ("path", string(path)),
                ]);
                if paths.insert(schema::key(&key)?, value).is_some() {
                    bail!("duplicate artifact path {key}");
                }
            }
            let Value::Map(mut record) =
                schema::json(serde_json::to_value(&artifact).into_diagnostic()?)?
            else {
                unreachable!()
            };
            record.remove("cid");
            record.remove("type");
            record.extend([
                (
                    "$type".into(),
                    string("vc.cov.silmaril.project.artifact.v1"),
                ),
                ("raw_cid".into(), string(&d.cid)),
                ("artifact_sid".into(), string(&d.blake3)),
                ("artifact_type".into(), string(artifact.r#type)),
                ("package".into(), string(package)),
                (
                    "storage".into(),
                    storage(cas.as_ref(), bytes, &d, threshold)?,
                ),
            ]);
            if artifacts
                .insert(schema::key(&d.cid)?, Value::Map(record))
                .is_some()
            {
                bail!("duplicate artifact {}", d.cid);
            }
        }
        for derivation in registry.derivations {
            let key = schema::key(&derivation.name)?;
            let Value::Map(mut record) =
                schema::json(serde_json::to_value(derivation).into_diagnostic()?)?
            else {
                unreachable!()
            };
            let inputs = record.remove("input").expect("inputs always serialized");
            record.insert("inputs".into(), inputs);
            record.insert(
                "$type".into(),
                string("vc.cov.silmaril.project.derivation.v1"),
            );
            if derivations.insert(key, Value::Map(record)).is_some() {
                bail!("duplicate derivation");
            }
        }
    }
    let stats = map([
        (
            "artifact_count",
            Value::Integer(i64::try_from(artifacts.len()).into_diagnostic()?),
        ),
        (
            "derivation_count",
            Value::Integer(i64::try_from(derivations.len()).into_diagnostic()?),
        ),
        ("object_count", Value::Integer(0)),
        ("problem_count", Value::Integer(0)),
        ("answer_count", Value::Integer(0)),
        ("edge_count", Value::Integer(0)),
        ("marking_count", Value::Integer(0)),
        ("root_verdicts", Value::Map(BTreeMap::new())),
    ]);
    let indexes = INDEXES
        .into_iter()
        .zip(
            [artifacts, paths, derivations]
                .into_iter()
                .chain(std::iter::repeat_with(BTreeMap::new)),
        )
        .map(|(name, entries)| {
            Ok((
                name.to_string(),
                Value::Link(Map::build(cas.clone(), entries).into_diagnostic()?.root()),
            ))
        })
        .collect::<Result<_>>()?;
    let imports = manifest
        .imports
        .into_iter()
        .map(|entry| {
            let mut fields = BTreeMap::from([("package".into(), string(&entry.package))]);
            if let Some(package) = lake_imports.get(&entry.package) {
                for field in ["url", "rev"] {
                    if let Some(value) = package[field].as_str() {
                        fields.insert(field.into(), string(value));
                    }
                }
            }
            if let Some(package) = lake_imports.get(&entry.package)
                && package["type"].as_str() == Some("path")
                && let Some(path) = package["dir"].as_str()
                && root.join(path).join("silmaril.toml").is_file()
            {
                let path = local_path(&root, path)?;
                if path == root {
                    bail!("local project import points to itself");
                }
                let import = run(
                    cas.clone(),
                    &path,
                    threshold,
                    ProjectionInputs::default(),
                    None,
                    None,
                    Vec::new(),
                )?;
                let root = super::verify::snapshot(cas.as_ref(), import)?;
                fields.insert(
                    "project_sid".into(),
                    super::verify::field(&root, "project_sid")?.clone(),
                );
                fields.insert("snapshot".into(), Value::Link(import));
            }
            Ok(Value::Map(fields))
        })
        .collect::<Result<_>>()?;
    let Value::Map(mut snapshot) = map([
        ("$type", string(SNAPSHOT)),
        ("schema_version", Value::Integer(1)),
        ("project_sid", string(sid)),
        ("name", string(name)),
        ("source_tree", Value::Link(directory(cas.clone(), source)?)),
        ("manifest_blob", Value::Link(manifest_blob)),
        ("imports", Value::List(imports)),
        ("judgments", Value::List(judgments)),
        ("indexes", Value::Map(indexes)),
        ("stats", stats),
    ]) else {
        unreachable!()
    };
    for (key, value) in [
        ("version", manifest.version),
        ("description", manifest.description),
        ("lean_toolchain", lean_toolchain),
    ] {
        if let Some(value) = value {
            snapshot.insert(key.into(), string(value));
        }
    }
    if let Some(cid) = registry_blob {
        snapshot.insert("registry_blob".into(), Value::Link(cid));
    }
    if let Some(parent) = parent {
        let previous = super::verify::snapshot(cas.as_ref(), parent)?;
        if super::verify::field(&previous, "project_sid")? != &string(sid) {
            bail!("parent has a different project SID");
        }
        snapshot.insert("parent".into(), Value::Link(parent));
    }
    if let Some(trust) = trust {
        snapshot.insert("trust".into(), Value::Link(trust));
    }
    if projection.dump.is_some() {
        super::sqlite::project(cas.clone(), &root, projection, threshold, &mut snapshot)?;
    }
    store::put_record(cas.as_ref(), &Value::Map(snapshot))
}

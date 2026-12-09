use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
    sync::Arc,
};

use covalence_cas_prolly::Map;
use covalence_cas_trait::{Cas, Put};
use covalence_lib_cid::{Blake3, Format};
use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;
use miette::{IntoDiagnostic, Result, bail, miette};
use sha2::{Digest, Sha256};

use super::{
    schema::{self, INDEXES, Link, SNAPSHOT},
    store,
};

pub fn fields(value: &Value) -> Result<&BTreeMap<String, Value>> {
    let Value::Map(fields) = value else {
        bail!("expected record map")
    };
    Ok(fields)
}

pub fn field<'a>(value: &'a Value, field: &str) -> Result<&'a Value> {
    fields(value)?
        .get(field)
        .ok_or_else(|| miette!("missing field {field}"))
}

pub fn index(root: &Value, name: &str, cas: Arc<dyn Cas>) -> Result<Map> {
    let cid = schema::link(field(field(root, "indexes")?, name)?)?;
    Ok(Map::open_read_through(cas, cid))
}

pub fn snapshot(cas: &dyn Cas, cid: Link) -> Result<Value> {
    let value = store::record(cas, cid)?;
    if field(&value, "$type")? != &schema::string(SNAPSHOT)
        || field(&value, "schema_version")? != &Value::Integer(1)
    {
        bail!("expected {SNAPSHOT}");
    }
    Ok(value)
}

#[derive(Default)]
pub struct Closure {
    pub blocks: usize,
    pub bytes: usize,
    pub xorbs: BTreeSet<Link>,
}

fn xorb_refs(value: &Value, found: &mut BTreeSet<Link>) -> Result<()> {
    match value {
        Value::Map(map) => {
            if map.get("kind") == Some(&schema::string("xorb"))
                && let Some(manifest) = map.get("manifest")
                && map.contains_key("raw_cid")
                && map.contains_key("sha256")
                && map.contains_key("size")
            {
                found.insert(schema::link(manifest)?);
            }
            for value in map.values() {
                xorb_refs(value, found)?;
            }
        }
        Value::List(values) => {
            for value in values {
                xorb_refs(value, found)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub fn closure(cas: Arc<dyn Cas>, root: Link, destination: Option<&dyn Cas>) -> Result<Closure> {
    snapshot(cas.as_ref(), root)?;
    walk(cas, root, |_, block| {
        if let Some(destination) = destination {
            Put::put(destination, block).into_diagnostic()?;
        }
        Ok(())
    })
}

/// The `vc.hiloop.site.v1` record a snapshot's projection links, if any.
pub fn site(cas: &dyn Cas, snapshot: Link) -> Result<Option<Link>> {
    let root = self::snapshot(cas, snapshot)?;
    let Some(projection) = fields(&root)?.get("projection") else {
        return Ok(None);
    };
    let projection = store::record(cas, schema::link(projection)?)?;
    fields(&projection)?
        .get("site")
        .map(schema::link)
        .transpose()
}

/// Check a site record as a root. Its closure is exactly the bytes it serves.
pub fn site_closure(cas: Arc<dyn Cas>, root: Link) -> Result<BTreeSet<Blake3>> {
    super::site::verify(cas.clone(), &store::record(cas.as_ref(), root)?, None)?;
    let mut blocks = BTreeSet::new();
    walk(cas, root, |cid, _| {
        blocks.insert(
            cid.raw_blake3()
                .ok_or_else(|| miette!("expected BLAKE3 CID"))?,
        );
        Ok(())
    })?;
    Ok(blocks)
}

fn walk(
    cas: Arc<dyn Cas>,
    root: Link,
    mut visit: impl FnMut(Link, Bytes) -> Result<()>,
) -> Result<Closure> {
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    let mut report = Closure::default();
    while let Some(cid) = pending.pop() {
        if !seen.insert(cid) {
            continue;
        }
        let block = store::get(cas.as_ref(), cid)?;
        report.bytes = report
            .bytes
            .checked_add(block.len())
            .ok_or_else(|| miette!("closure size overflow"))?;
        match cid.format() {
            Format::DRISL_BLAKE3 => {
                let value = schema::decode(cid, &block)?;
                xorb_refs(&value, &mut report.xorbs)?;
                if fields(&value).ok().and_then(|v| v.get("$type"))
                    == Some(&schema::string(SNAPSHOT))
                {
                    validate_snapshot(&cas, &value)?;
                }
                // Native links in directory tuples travel through the same closure
                // as record links, including raw Explorer leaves.
                pending.extend(value.events().filter_map(|event| match event {
                    covalence_lib_dasl::Event::Link(cid) => Some(cid),
                    _ => None,
                }));
            }
            Format::BLAKE3 => {}
            _ => bail!("unsupported block format {cid}"),
        }
        visit(cid, block)?;
    }
    report.blocks = seen.len();
    Ok(report)
}

fn validate_snapshot(cas: &Arc<dyn Cas>, snapshot: &Value) -> Result<()> {
    if field(snapshot, "schema_version")? != &Value::Integer(1) {
        bail!("unsupported project snapshot schema version");
    }
    let Value::String(sid) = field(snapshot, "project_sid")? else {
        bail!("invalid project SID");
    };
    if sid.len() != 64 || data_encoding::HEXLOWER.decode(sid.as_bytes()).is_err() {
        bail!("invalid project SID");
    }
    let trees = covalence_cas_fs::Trees::new(cas.clone());
    let source = schema::link(field(snapshot, "source_tree")?)?;
    if trees
        .load(source)
        .into_diagnostic()?
        .is_none_or(|dir| dir.mode() != covalence_cas_fs::LeafMode::Bytes)
    {
        bail!("missing or invalid project source tree");
    }
    if let Some(parent) = fields(snapshot)?.get("parent") {
        let parent = self::snapshot(cas.as_ref(), schema::link(parent)?)?;
        if field(&parent, "project_sid")? != &schema::string(sid) {
            bail!("parent has a different project SID");
        }
    }
    if let Some(dump) = fields(snapshot)?.get("dump") {
        storage_bytes(cas.as_ref(), field(dump, "storage")?)?;
    }
    if let Some(projection) = fields(snapshot)?.get("projection") {
        let projection = store::record(cas.as_ref(), schema::link(projection)?)?;
        super::sqlite::verify(cas.as_ref(), &projection)?;
        let record = fields(&projection)?;
        match (record.get("explorer_tree"), record.get("site")) {
            (None, None) => {}
            (Some(tree), Some(site)) => {
                // The site record restates the projection for a gateway. Bind
                // it to the tree and to the database checked above.
                let sqlite = field(&projection, "sqlite")?;
                let site = store::record(cas.as_ref(), schema::link(site)?)?;
                if field(&site, "tree")? != tree
                    || field(field(&site, "blobs")?, super::site::SQLITE_PATH)? != sqlite
                {
                    bail!("site record does not match the projection");
                }
                super::site::verify(cas.clone(), &site, Some(sqlite))?;
            }
            _ => bail!("projection explorer_tree and site must appear together"),
        }
    }

    if let Some(trust) = fields(snapshot)?.get("trust") {
        super::trust::verify(
            cas.as_ref(),
            &store::record(cas.as_ref(), schema::link(trust)?)?,
        )?;
    }
    for name in INDEXES {
        let map = index(snapshot, name, cas.clone())?;
        map.verify().into_diagnostic()?;
        for entry in map.range(..).into_diagnostic()? {
            let (key, value) = entry.into_diagnostic()?;
            schema::key(std::str::from_utf8(&key).into_diagnostic()?)?;
            let kind = match name {
                "artifacts" => "artifact",
                "derivations" => "derivation",
                "objects" => "object",
                "problems" => "problem",
                "answers" => "answer",
                "edges" => "edge",
                "markings" => "marking",
                _ => continue,
            };
            if field(&value, "$type")?
                != &schema::string(format!("vc.cov.silmaril.project.{kind}.v1"))
            {
                bail!("wrong record type in {name}");
            }
            if name == "artifacts" {
                if field(&value, "raw_cid")?
                    != &schema::string(std::str::from_utf8(&key).into_diagnostic()?)
                {
                    bail!("artifact key does not match raw CID");
                }
                artifact(cas.as_ref(), &value)?;
            }
        }
    }
    Ok(())
}

fn artifact(cas: &dyn Cas, artifact: &Value) -> Result<()> {
    if field(artifact, "$type")? != &schema::string("vc.cov.silmaril.project.artifact.v1") {
        bail!("invalid artifact type");
    }
    let Some(storage) = fields(artifact)?.get("storage") else {
        return Ok(());
    };
    let bytes = storage_bytes(cas, storage)?;
    let d = super::super::hash::Digests::of(&bytes);
    let size = Value::Integer(i64::try_from(d.size).into_diagnostic()?);
    if field(artifact, "raw_cid")? != &schema::string(&d.cid)
        || field(artifact, "artifact_sid")? != &schema::string(&d.blake3)
        || field(artifact, "git_sha1")? != &schema::string(&d.git_sha1)
        || field(artifact, "sha256")? != &schema::string(&d.sha256)
        || field(storage, "sha256")? != &schema::string(&d.sha256)
        || field(artifact, "size")? != &size
        || field(storage, "size")? != &size
    {
        bail!("artifact digest mismatch for {}", d.cid);
    }
    if let Some(raw_cid) = fields(storage)?.get("raw_cid")
        && raw_cid != &schema::string(&d.cid)
    {
        bail!("Xorb storage raw CID mismatch for {}", d.cid);
    }
    Ok(())
}

pub fn storage_bytes(cas: &dyn Cas, storage: &Value) -> Result<covalence_lib_data::Bytes> {
    let bytes = match field(storage, "kind")? {
        Value::String(kind) if kind == "raw" => {
            let cid = schema::link(field(storage, "blob")?)?;
            if cid.format() != Format::BLAKE3 {
                bail!("expected raw blob CID");
            }
            store::get(cas, cid)?
        }
        Value::String(kind) if kind == "xorb" => {
            let cid = schema::link(field(storage, "manifest")?)?;
            if cid.format() != Format::DRISL_BLAKE3 {
                bail!("expected Xorb manifest CID");
            }
            covalence_cas_xorb::get_large_blob_bytes(cas, &cid.into()).into_diagnostic()?
        }
        _ => bail!("invalid storage kind"),
    };

    let d = super::super::hash::Digests::of(&bytes);
    if field(storage, "size")? != &Value::Integer(i64::try_from(d.size).into_diagnostic()?)
        || field(storage, "sha256")? != &schema::string(&d.sha256)
    {
        bail!("storage digest mismatch for {}", d.cid);
    }
    if field(storage, "kind")? == &schema::string("xorb")
        && field(storage, "raw_cid")? != &schema::string(&d.cid)
    {
        bail!("Xorb storage raw CID mismatch for {}", d.cid);
    }
    Ok(bytes)
}

/// Check that a `StorageRef` has exactly the fields of its kind, with the
/// types a reader relies on. Returns whether it is Xorb storage.
pub fn storage_shape(storage: &Value) -> Result<bool> {
    let keys: Vec<_> = fields(storage)?.keys().map(String::as_str).collect();
    let xorb = match field(storage, "kind")? {
        Value::String(kind) if kind == "raw" => false,
        Value::String(kind) if kind == "xorb" => true,
        _ => bail!("invalid storage kind"),
    };
    if xorb && keys != ["kind", "manifest", "raw_cid", "sha256", "size"] {
        bail!("invalid Xorb storage reference");
    }
    if !xorb && keys != ["blob", "kind", "sha256", "size"] {
        bail!("invalid raw storage reference");
    }
    let (name, format) = if xorb {
        ("manifest", Format::DRISL_BLAKE3)
    } else {
        ("blob", Format::BLAKE3)
    };
    if schema::link(field(storage, name)?)?.format() != format {
        bail!(
            "expected a {} CID",
            if xorb { "Xorb manifest" } else { "raw blob" }
        );
    }
    if !matches!(field(storage, "size")?, Value::Integer(size) if *size >= 0)
        || !matches!(field(storage, "sha256")?, Value::String(sha) if sha.len() == 64
            && sha.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))
    {
        bail!("invalid storage size or SHA-256");
    }
    Ok(xorb)
}

/// Stream a `StorageRef`'s logical bytes to `out` without holding a large
/// blob in memory. The reference must pass [`storage_shape`], and its size,
/// SHA-256 and raw CID must describe the bytes. `out` may receive bytes
/// before an error is returned.
pub fn storage_copy(cas: &dyn Cas, storage: &Value, out: &mut dyn Write) -> Result<()> {
    struct Tee<'a>(&'a mut Sha256, &'a mut dyn Write);
    impl Write for Tee<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let n = self.1.write(bytes)?;
            self.0.update(&bytes[..n]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            self.1.flush()
        }
    }
    let xorb = storage_shape(storage)?;
    let size = field(storage, "size")?;
    let length = |bytes: u64| i64::try_from(bytes).map(Value::Integer).into_diagnostic();
    let mut sha = Sha256::new();
    if xorb {
        let cid = schema::link(field(storage, "manifest")?)?;
        let blob = covalence_cas_xorb::XorbStore::open(cas, &cid.into()).into_diagnostic()?;
        if size != &length(blob.manifest().total_bytes())?
            || field(storage, "raw_cid")? != &schema::string(blob.manifest().blob_cid().to_string())
        {
            bail!("Xorb storage size or raw CID mismatch for {cid}");
        }
        // Reconstruction checks every pack and the whole-file BLAKE3 CID.
        blob.write_to(&mut Tee(&mut sha, out)).into_diagnostic()?;
    } else {
        let cid = schema::link(field(storage, "blob")?)?;
        let bytes = store::get(cas, cid)?;
        if size != &length(bytes.len() as u64)? {
            bail!("storage size mismatch for {cid}");
        }
        Tee(&mut sha, out).write_all(&bytes).into_diagnostic()?;
    }
    if field(storage, "sha256")? != &schema::string(super::super::hash::hex(&sha.finalize())) {
        bail!("storage digest mismatch");
    }
    Ok(())
}

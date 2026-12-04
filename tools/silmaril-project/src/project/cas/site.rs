//! The generic `vc.hiloop.site.v1` record, the contract between a site
//! producer and a gateway. A raw-leaf `covalence.fs.dir.v1` tree holds the
//! small files. `blobs` mounts each large file as a typed `StorageRef` at an
//! exact absolute path. Nothing in the record is specific to Silmaril.

use std::{collections::BTreeMap, io, path::Path, sync::Arc};

use covalence_cas_fs::{EntryKind, Trees};
use covalence_cas_trait::Cas;
use covalence_lib_cid::Cid;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, bail, miette};

use super::{
    explorer,
    schema::{self, Link, string},
    store,
    verify::{field, fields, storage_copy, storage_shape},
};

pub const SITE: &str = "vc.hiloop.site.v1";
/// The mount path of the projection database.
pub const SQLITE_PATH: &str = "/project.sqlite";
const FIELDS: [&str; 9] = [
    "$type",
    "tree",
    "blobs",
    "fallback",
    "not_found",
    "immutable",
    "isolation",
    "csp",
    "source_cid",
];

/// A header-safe policy: printable ASCII and spaces.
fn check_csp(csp: &str) -> Result<()> {
    if csp.is_empty() || !csp.bytes().all(|b| b == b' ' || b.is_ascii_graphic()) {
        bail!("site csp must be nonempty printable ASCII");
    }
    Ok(())
}

#[derive(Default)]
pub struct Options {
    pub fallback: Option<String>,
    pub not_found: Option<String>,
    pub immutable: Vec<String>,
    pub isolation: Option<String>,
    pub csp: Option<String>,
    pub source_cid: Option<Cid>,
}

pub fn pack(cas: Arc<dyn Cas>, dir: &Path, threshold: usize, options: Options) -> Result<Link> {
    let (tree, blobs) = explorer::pack(cas.clone(), dir, None, threshold)?;
    let site = record(tree, blobs, options)?;
    verify(cas.clone(), &site, None)?;
    store::put_record(cas.as_ref(), &site)
}

/// Build the record. Absent optional fields are omitted.
pub fn record(tree: Link, blobs: explorer::Blobs, options: Options) -> Result<Value> {
    let mut site = BTreeMap::from([
        ("$type".to_string(), string(SITE)),
        ("tree".to_string(), Value::Link(tree)),
    ]);
    if !blobs.is_empty() {
        site.insert("blobs".into(), Value::Map(blobs));
    }
    if let Some(csp) = &options.csp {
        check_csp(csp)?;
    }
    if !options.immutable.is_empty() {
        site.insert(
            "immutable".into(),
            Value::List(options.immutable.into_iter().map(string).collect()),
        );
    }
    for (key, value) in [
        ("fallback", options.fallback),
        ("not_found", options.not_found),
        ("isolation", options.isolation),
        ("csp", options.csp),
        ("source_cid", options.source_cid.map(|cid| cid.to_string())),
    ] {
        if let Some(value) = value {
            site.insert(key.into(), string(value));
        }
    }
    Ok(Value::Map(site))
}

/// Split an absolute site path into its validated components.
pub fn components(path: &str) -> Result<Vec<&str>> {
    let parts: Vec<_> = path
        .strip_prefix('/')
        .ok_or_else(|| miette!("site path {path:?} must be absolute"))?
        .split('/')
        .collect();
    if parts.len() > explorer::MAX_DEPTH + 1 {
        bail!("site path {path:?} is too deep");
    }
    for part in &parts {
        explorer::name(part.as_bytes())?;
    }
    Ok(parts)
}

fn text<'a>(site: &'a Value, name: &str) -> Result<Option<&'a str>> {
    match fields(site)?.get(name) {
        None => Ok(None),
        Some(Value::String(text)) => Ok(Some(text)),
        Some(_) => bail!("site {name} must be text"),
    }
}

/// Check a site record and everything it serves: the tree, each blob's
/// bytes, and that every path has exactly one source. Snapshot verification
/// supplies its already checked SQLite `StorageRef` and uses the projection's
/// reserved database path and portable block limit.
pub fn verify(cas: Arc<dyn Cas>, site: &Value, projection_sqlite: Option<&Value>) -> Result<()> {
    let record = fields(site)?;
    if record.get("$type") != Some(&string(SITE)) {
        bail!("expected {SITE}");
    }
    if let Some(key) = record.keys().find(|key| !FIELDS.contains(&key.as_str())) {
        bail!("unsupported site field {key:?}");
    }
    let tree = schema::link(field(site, "tree")?)?;
    let projection = projection_sqlite.is_some();
    let raw_limit = explorer::raw_limit(projection) as i64;
    explorer::verify(cas.clone(), tree, projection)?;
    let empty = BTreeMap::new();
    let blobs = match record.get("blobs") {
        None => &empty,
        Some(Value::Map(blobs)) => blobs,
        Some(_) => bail!("site blobs must be a map"),
    };
    let trees = Trees::new(cas.clone());
    for (path, storage) in blobs {
        let parts = components(path)?;
        if projection && path != SQLITE_PATH && path.eq_ignore_ascii_case(SQLITE_PATH) {
            bail!("site blob {path} is a case variant of the reserved {SQLITE_PATH}");
        }
        for (end, _) in path.match_indices('/').skip(1) {
            if blobs.contains_key(&path[..end]) {
                bail!("site blob {path} is nested under blob {}", &path[..end]);
            }
        }
        // A gateway looks up blobs before the tree. Keep one source per path.
        let mut directory = tree;
        for (index, part) in parts.iter().enumerate() {
            let node = trees
                .load(directory)
                .into_diagnostic()?
                .ok_or_else(|| miette!("missing site directory {directory}"))?;
            match node.child(part.as_bytes()) {
                None => break,
                Some(entry)
                    if matches!(entry.kind, EntryKind::Directory) && index + 1 < parts.len() =>
                {
                    directory = entry.cid;
                }
                Some(_) => bail!("site blob {path} collides with the site tree"),
            }
        }
        if !storage_shape(storage)?
            && !matches!(field(storage, "size")?, Value::Integer(size) if *size <= raw_limit)
        {
            bail!("site blob {path} exceeds the {raw_limit}-byte raw block limit");
        }
        if Some(storage) != projection_sqlite {
            storage_copy(cas.as_ref(), storage, &mut io::sink())?;
        }
    }
    for name in ["fallback", "not_found"] {
        if let Some(path) = text(site, name)? {
            components(path)?;
        }
    }
    match record.get("immutable") {
        None => {}
        Some(Value::List(prefixes))
            if prefixes
                .iter()
                .all(|prefix| matches!(prefix, Value::String(p) if p.starts_with('/'))) => {}
        Some(_) => bail!("site immutable must be a list of absolute path prefixes"),
    }
    if text(site, "isolation")?.is_some_and(|isolation| isolation != "cross-origin") {
        bail!("unsupported site isolation");
    }
    if let Some(csp) = text(site, "csp")? {
        check_csp(csp)?;
    }
    if let Some(cid) = text(site, "source_cid")? {
        cid.parse::<covalence_lib_cid::Cid>().into_diagnostic()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use covalence_cas_memory::MemoryCas;

    use super::{
        super::{pack, store},
        *,
    };

    fn raw(cas: &dyn Cas, bytes: &[u8]) -> Value {
        let digests = crate::project::hash::Digests::of(bytes);
        pack::storage(cas, bytes.to_vec(), &digests, usize::MAX).unwrap()
    }

    fn rejects(cas: &Arc<MemoryCas>, site: &Value, reason: &str) {
        let error = verify(cas.clone(), site, None).unwrap_err().to_string();
        assert!(error.contains(reason), "{error}");
    }

    #[test]
    fn accepts_only_the_generic_record_with_one_source_per_path() {
        let cas = Arc::new(MemoryCas::default());
        let leaf = store::put_raw(cas.as_ref(), b"<h1>site</h1>".to_vec()).unwrap();
        let assets = pack::directory(cas.clone(), vec![pack::leaf("app.js", leaf)]).unwrap();
        let tree = pack::directory(
            cas.clone(),
            vec![
                covalence_cas_fs::Entry {
                    name: b"assets".to_vec().into(),
                    kind: EntryKind::Directory,
                    cid: assets,
                },
                pack::leaf("index.html", leaf),
            ],
        )
        .unwrap();
        let blob = raw(cas.as_ref(), b"large file");
        let site = |paths: &[&str]| {
            let blobs = paths
                .iter()
                .map(|p| (p.to_string(), blob.clone()))
                .collect();
            record(
                tree,
                blobs,
                Options {
                    csp: Some("default-src 'self'".into()),
                    ..Default::default()
                },
            )
            .unwrap()
        };
        let good = site(&["/assets/data.bin", "/media/clip.bin", SQLITE_PATH]);
        verify(cas.clone(), &good, None).unwrap();
        assert_eq!(
            fields(&good).unwrap().keys().collect::<Vec<_>>(),
            ["$type", "blobs", "csp", "tree"]
        );
        // A record without large files omits the optional map.
        let bare = record(tree, BTreeMap::new(), Options::default()).unwrap();
        verify(cas.clone(), &bare, None).unwrap();
        assert_eq!(
            fields(&bare).unwrap().keys().collect::<Vec<_>>(),
            ["$type", "tree"]
        );

        for (path, reason) in [
            ("/index.html", "collides with the site tree"),
            ("/assets", "collides with the site tree"),
            ("/index.html/part", "collides with the site tree"),
            ("relative.bin", "must be absolute"),
            ("/a//b", "unsafe Explorer filename"),
            ("/a/../b", "unsafe Explorer filename"),
            ("/", "unsafe Explorer filename"),
        ] {
            rejects(&cas, &site(&[path]), reason);
        }
        let variant = site(&["/Project.SQLite"]);
        verify(cas.clone(), &variant, None).unwrap();
        assert!(
            verify(cas.clone(), &variant, Some(&blob))
                .unwrap_err()
                .to_string()
                .contains("case variant of the reserved")
        );
        rejects(&cas, &site(&["/a", "/a/b"]), "nested under blob /a");

        let edit = |name: &str, value: Value| {
            let Value::Map(mut site) = good.clone() else {
                unreachable!()
            };
            site.insert(name.into(), value);
            Value::Map(site)
        };
        rejects(
            &cas,
            &edit("$type", string("vc.hiloop.site.v2")),
            "expected",
        );
        rejects(
            &cas,
            &edit("headers", string("x")),
            "unsupported site field",
        );
        rejects(&cas, &edit("csp", string("a\r\nb")), "printable ASCII");
        rejects(&cas, &edit("isolation", string("none")), "isolation");
        rejects(&cas, &edit("source_cid", string("not a cid")), "");
        rejects(&cas, &edit("fallback", string("index.html")), "absolute");
        verify(cas.clone(), &edit("fallback", string("/index.html")), None).unwrap();

        // Every field of a blob reference is checked against its bytes.
        let tamper = |name: &str, value: Value| {
            let Value::Map(mut storage) = blob.clone() else {
                unreachable!()
            };
            storage.insert(name.into(), value);
            let blobs = BTreeMap::from([(SQLITE_PATH.to_string(), Value::Map(storage))]);
            record(tree, blobs, Options::default()).unwrap()
        };
        rejects(&cas, &tamper("size", Value::Integer(9)), "size mismatch");
        rejects(
            &cas,
            &tamper("sha256", string("0".repeat(64))),
            "digest mismatch",
        );
        rejects(
            &cas,
            &tamper("sha256", string("00")),
            "invalid storage size or SHA-256",
        );
        rejects(
            &cas,
            &tamper("size", Value::Integer(-1)),
            "invalid storage size or SHA-256",
        );
        rejects(&cas, &tamper("extra", Value::Integer(0)), "invalid raw");
        rejects(&cas, &tamper("kind", string("xorb")), "invalid Xorb");
        rejects(
            &cas,
            &tamper("kind", string("inline")),
            "invalid storage kind",
        );
        let absent = Value::Link(schema::encode(&string("absent")).unwrap().0);
        rejects(&cas, &tamper("blob", absent), "expected a raw blob CID");
    }
}

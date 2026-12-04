use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{self, Read, Write},
    path::Path,
    sync::Arc,
};

use covalence_cas_trait::Cas;
use covalence_cas_xorb::{XorbStore, put_large_blob};
use covalence_lib_cid::{Format, Multicodec};
use covalence_lib_dasl::Value;
use covalence_sqlite_cas::{
    Database, Options,
    verify::{Manifest, Verification},
};
use miette::{IntoDiagnostic, Result, bail, miette};
use sha2::{Digest, Sha256};

use super::{
    pack::{ProjectionInputs, storage},
    schema::{self, Link, map, string},
    store,
    verify::{field, fields, storage_bytes},
};
use crate::project::{
    checked,
    hash::{Digests, hex},
    read_dump, sql,
};

pub fn project(
    cas: Arc<dyn Cas>,
    root: &Path,
    inputs: ProjectionInputs<'_>,
    threshold: usize,
    snapshot: &mut BTreeMap<String, Value>,
) -> Result<()> {
    let dump_path = inputs
        .dump
        .ok_or_else(|| miette!("projection requires --dump"))?;
    let outcome = checked(root, dump_path)?;
    if !outcome.errors.is_empty() {
        bail!(
            "project check failed: {}",
            outcome.errors.into_iter().collect::<Vec<_>>().join("\n")
        );
    }
    super::records::write(cas.clone(), snapshot, &outcome.db)?;
    let dump_file = root.join(dump_path);
    let dump = read_dump(&dump_file)?;
    let dump_bytes = fs::read(&dump_file).into_diagnostic()?;
    let d = Digests::of(&dump_bytes);
    snapshot.insert(
        "dump".into(),
        map([
            ("schema", string(dump.schema)),
            ("toolchain", string(dump.toolchain)),
            ("storage", storage(cas.as_ref(), dump_bytes, &d, threshold)?),
        ]),
    );
    let sql = sql::text(&outcome.db)?;
    let temp = tempfile::tempdir().into_diagnostic()?;
    let database = temp.path().join("project.sqlite");
    let page_size = if let Some(input) = inputs.sqlite {
        // Check the exact captured bytes in isolation from any source journals.
        fs::copy(root.join(input), &database).into_diagnostic()?;
        let mut header = [0; 20];
        File::open(&database)
            .into_diagnostic()?
            .read_exact(&mut header)
            .into_diagnostic()?;
        if &header[..16] != b"SQLite format 3\0" || header[18..20] != [1, 1] {
            bail!("--sqlite requires a standalone SQLite database in rollback journal mode");
        }
        let conn = rusqlite::Connection::open_with_flags(
            &database,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY,
        )
        .into_diagnostic()?;
        conn.execute_batch("PRAGMA trusted_schema = OFF")
            .into_diagnostic()?;
        let page_size: u32 = conn
            .query_row("PRAGMA page_size", [], |row| row.get(0))
            .into_diagnostic()?;
        if sql::logical_dump(&conn)? != sql {
            bail!("--sqlite canonical project rows differ from the checked dump");
        }
        page_size
    } else {
        let page_size = 4096;
        sql::write_db(&sql, &database, Some(page_size))?;
        page_size
    };
    let explorer_tree = inputs
        .explorer_dir
        .map(|path| super::explorer::pack(cas.clone(), &root.join(path), &database))
        .transpose()?;
    let manifest = Manifest::read(
        Multicodec::BLAKE3,
        page_size.into(),
        File::open(&database).into_diagnostic()?,
    )
    .into_diagnostic()?;
    let sqlite = pack_database(
        cas.as_ref(),
        &database,
        manifest.size(),
        threshold,
        inputs.explorer_dir.is_some() || inputs.sqlite.is_some(),
    )?;
    let manifest = store::put_record(cas.as_ref(), &manifest.to_value())?;
    let d = Digests::of(sql.as_bytes());
    let canonical = storage(cas.as_ref(), sql.into_bytes(), &d, threshold)?;
    let Value::Map(mut projection) = map([
        ("$type", string("vc.cov.silmaril.project.projection.v1")),
        ("db_schema", string("silmaril.project-db.v0.1")),
        ("projector_version", string(env!("CARGO_PKG_VERSION"))),
        ("canonical_sql_sha256", string(d.sha256)),
        ("canonical_sql", canonical),
        ("sqlite", sqlite),
        ("sqlite_manifest", Value::Link(manifest)),
        ("sqlite_page_size", Value::Integer(page_size.into())),
        ("httpvfs", Value::Bool(true)),
    ]) else {
        unreachable!()
    };
    if let Some(tree) = explorer_tree {
        projection.insert("explorer_tree".into(), Value::Link(tree));
    }
    snapshot.insert(
        "projection".into(),
        Value::Link(store::put_record(cas.as_ref(), &Value::Map(projection))?),
    );
    Ok(())
}

fn pack_database(
    cas: &dyn Cas,
    path: &Path,
    size: u64,
    threshold: usize,
    bounded: bool,
) -> Result<Value> {
    let threshold = if bounded {
        threshold.min(super::xorb::MAX_BLOCK_BYTES)
    } else {
        threshold
    };
    if size <= threshold as u64 {
        let bytes = fs::read(path).into_diagnostic()?;
        let digests = Digests::of(&bytes);
        return storage(cas, bytes, &digests, threshold);
    }
    let mut file = File::open(path).into_diagnostic()?;
    let mut sha = Sha256::new();
    let mut reader = ShaReader {
        file: &mut file,
        sha: &mut sha,
    };
    let (blob, manifest) = if bounded {
        super::xorb::pack(cas, &mut reader)?
    } else {
        // Preserve the existing pack layout for legacy dump-only snapshots.
        put_large_blob(cas, &mut reader, &Default::default()).into_diagnostic()?
    };
    Ok(map([
        ("kind", string("xorb")),
        ("manifest", Value::Link(manifest.cast().into_diagnostic()?)),
        ("raw_cid", string(blob.blob_cid().to_string())),
        (
            "size",
            Value::Integer(i64::try_from(size).into_diagnostic()?),
        ),
        ("sha256", string(hex(&sha.finalize()))),
    ]))
}

struct ShaReader<'a> {
    file: &'a mut File,
    sha: &'a mut Sha256,
}

impl Read for ShaReader<'_> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        let n = self.file.read(bytes)?;
        self.sha.update(&bytes[..n]);
        Ok(n)
    }
}

pub fn query(
    cas: Arc<dyn Cas>,
    snapshot: Link,
    verified: bool,
    sql: &str,
    xorb_endpoint: Option<&str>,
) -> Result<()> {
    let root = super::verify::snapshot(cas.as_ref(), snapshot)?;
    let projection = store::record(cas.as_ref(), schema::link(field(&root, "projection")?)?)?;
    let sqlite = field(&projection, "sqlite")?;
    let (cas, cid) = if field(sqlite, "kind")? == &string("xorb") {
        let manifest = schema::link(field(sqlite, "manifest")?)?;
        let store = super::store::XorbBlob::open(cas.clone(), manifest.into())?;
        let cid = store.cid;
        if field(sqlite, "raw_cid")? != &string(cid.to_string()) {
            bail!("Xorb SQLite CID mismatch");
        }
        let options = options(cas.as_ref(), &projection, verified)?;
        let source = if let Some(endpoint) = xorb_endpoint {
            super::http::xorb_reader(endpoint, cid, manifest)?
        } else {
            Arc::new(store) as Arc<dyn Cas>
        };
        return execute(
            Database::open(source, &cid.into(), options).into_diagnostic()?,
            sql,
        );
    } else {
        let cid = schema::link(field(sqlite, "blob")?)?;
        if field(sqlite, "kind")? != &string("raw") || cid.format() != Format::BLAKE3 {
            bail!("invalid SQLite storage reference");
        }
        (cas, cid)
    };
    let options = options(cas.as_ref(), &projection, verified)?;
    execute(
        Database::open(cas, &cid.into(), options).into_diagnostic()?,
        sql,
    )
}

fn options(cas: &dyn Cas, projection: &Value, verified: bool) -> Result<Options> {
    let mut options = Options::new();
    if verified {
        let manifest = schema::link(field(projection, "sqlite_manifest")?)?;
        options = options.verification(Verification::manifest(
            Manifest::load(cas, &manifest.into()).into_diagnostic()?,
        ));
    }
    Ok(options)
}

fn execute(db: Database, sql: &str) -> Result<()> {
    let conn = db.connect().into_diagnostic()?;
    conn.set_attached_limit(0).into_diagnostic()?;
    conn.disable_trusted_schema().into_diagnostic()?;
    let mut stmt = conn.prepare(sql).into_diagnostic()?;
    let count = stmt.column_count();
    let mut rows = stmt.rows(()).into_diagnostic()?;
    while let Some(mut row) = rows.next().into_diagnostic()? {
        let values = (0..count)
            .map(|i| {
                row.column::<Option<String>>(i)
                    .or_else(|_| row.column::<i64>(i).map(|v| Some(v.to_string())))
                    .or_else(|_| row.column::<f64>(i).map(|v| Some(v.to_string())))
                    .or_else(|_| {
                        row.column::<Vec<u8>>(i)
                            .map(|v| Some(crate::project::hash::hex(&v)))
                    })
            })
            .collect::<std::result::Result<Vec<_>, _>>()
            .into_diagnostic()?;
        println!(
            "{}",
            values
                .iter()
                .map(|v| v.as_deref().unwrap_or("NULL"))
                .collect::<Vec<_>>()
                .join("\t")
        );
    }
    Ok(())
}

pub fn verify(cas: &dyn Cas, projection: &Value) -> Result<()> {
    if field(projection, "$type")? != &string("vc.cov.silmaril.project.projection.v1")
        || field(projection, "db_schema")? != &string("silmaril.project-db.v0.1")
    {
        bail!("unexpected project projection schema");
    }
    if let Some(sql) = fields(projection)?.get("canonical_sql") {
        let bytes = storage_bytes(cas, sql)?;
        if field(projection, "canonical_sql_sha256")? != &string(Digests::of(&bytes).sha256) {
            bail!("canonical SQL SHA-256 mismatch");
        }
    }
    if let Some(sqlite) = fields(projection)?.get("sqlite") {
        let manifest = fields(projection)?
            .get("sqlite_manifest")
            .map(|value| {
                let value = store::record(cas, schema::link(value)?)?;
                Manifest::from_value(&value).into_diagnostic()
            })
            .transpose()?;
        if field(sqlite, "kind")? == &string("xorb") {
            let cid = schema::link(field(sqlite, "manifest")?)?;
            let blob = XorbStore::open(cas, &cid.into()).into_diagnostic()?;
            let size = blob.manifest().total_bytes();
            if field(sqlite, "size")? != &Value::Integer(i64::try_from(size).into_diagnostic()?)
                || field(sqlite, "raw_cid")? != &string(blob.manifest().blob_cid().to_string())
            {
                bail!("SQLite Xorb size or raw CID mismatch");
            }
            let mut check = SqliteVerifier::new(manifest.as_ref(), size)?;
            blob.write_to(&mut check).into_diagnostic()?;
            if field(sqlite, "sha256")? != &string(hex(&check.sha.finalize())) {
                bail!("SQLite Xorb SHA-256 mismatch");
            }
        } else {
            let bytes = storage_bytes(cas, sqlite)?;
            if let Some(manifest) = manifest {
                let expected = Manifest::blake3(manifest.chunk_size(), &bytes).into_diagnostic()?;
                if manifest != expected {
                    bail!("SQLite verification manifest mismatch");
                }
            }
        }
    }
    Ok(())
}

/// Xorb writes arbitrary chunk boundaries. Check SQLite pages incrementally
/// and let XorbStore validate the whole BLAKE3 CID during reconstruction.
struct SqliteVerifier<'a> {
    sha: Sha256,
    manifest: Option<&'a Manifest>,
    size: u64,
    offset: u64,
    page: blake3::Hasher,
}

impl<'a> SqliteVerifier<'a> {
    fn new(manifest: Option<&'a Manifest>, size: u64) -> Result<Self> {
        if manifest.is_some_and(|m| m.size() != size || m.hash() != Multicodec::BLAKE3) {
            bail!("SQLite verification manifest mismatch");
        }
        Ok(Self {
            sha: Sha256::new(),
            manifest,
            size,
            offset: 0,
            page: blake3::Hasher::new(),
        })
    }
}

impl Write for SqliteVerifier<'_> {
    fn write(&mut self, mut bytes: &[u8]) -> io::Result<usize> {
        let len = bytes.len();
        self.sha.update(bytes);
        if let Some(manifest) = self.manifest {
            let page_size = manifest.chunk_size();
            while !bytes.is_empty() {
                let page_index = self.offset / page_size;
                let end = ((page_index + 1) * page_size).min(self.size);
                let n = (end - self.offset).min(bytes.len() as u64) as usize;
                let (head, rest) = bytes.split_at(n);
                self.page.update(head);
                self.offset += n as u64;
                if self.offset == end {
                    if manifest.digest(page_index) != Some(self.page.finalize().as_bytes())
                        || n == 0
                    {
                        return Err(io::Error::other("SQLite verification manifest mismatch"));
                    }
                    self.page.reset();
                }
                bytes = rest;
            }
        }
        Ok(len)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

use std::{collections::BTreeMap, fs, path::Path, sync::Arc};

use covalence_cas_trait::Cas;
use covalence_lib_cid::Format;
use covalence_lib_dasl::Value;
use covalence_sqlite_cas::{
    Database, Options,
    verify::{Manifest, Verification},
};
use miette::{IntoDiagnostic, Result, bail, miette};

use super::{
    pack::{ProjectionInputs, storage},
    schema::{self, Link, map, string},
    store,
    verify::field,
};
use crate::project::{checked, hash::Digests, read_dump, sql};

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
    let path = temp.path().join("project.sqlite");
    let (bytes, page_size) = if let Some(input) = inputs.sqlite {
        let bytes = fs::read(root.join(input)).into_diagnostic()?;
        // Check the exact captured bytes in isolation from any source journals.
        if bytes.get(..16) != Some(b"SQLite format 3\0") || bytes.get(18..20) != Some(&[1, 1]) {
            bail!("--sqlite requires a standalone SQLite database in rollback journal mode");
        }
        fs::write(&path, &bytes).into_diagnostic()?;
        let conn = rusqlite::Connection::open_with_flags(
            &path,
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
        (bytes, page_size)
    } else {
        let page_size = 4096;
        sql::write_db(&sql, &path, Some(page_size))?;
        (fs::read(path).into_diagnostic()?, page_size)
    };
    let explorer_tree = inputs
        .explorer_dir
        .map(|path| super::explorer::pack(cas.clone(), &root.join(path), &bytes))
        .transpose()?;
    let manifest = Manifest::blake3(page_size.into(), &bytes).into_diagnostic()?;
    let manifest = store::put_record(cas.as_ref(), &manifest.to_value())?;
    let d = Digests::of(&bytes);
    let sqlite = storage(cas.as_ref(), bytes, &d, threshold)?;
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
    use super::verify::{fields, storage_bytes};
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
        let bytes = storage_bytes(cas, sqlite)?;
        if let Some(manifest) = fields(projection)?.get("sqlite_manifest") {
            let cid = schema::link(manifest)?;
            let actual = store::record(cas, cid)?;
            let manifest = Manifest::from_value(&actual).into_diagnostic()?;
            let expected = Manifest::blake3(manifest.chunk_size(), &bytes).into_diagnostic()?;
            if actual != expected.to_value() {
                bail!("SQLite verification manifest mismatch");
            }
        }
    }
    Ok(())
}

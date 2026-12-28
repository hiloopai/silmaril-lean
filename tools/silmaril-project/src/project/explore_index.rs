//! Build the bounded, read-only landing pages described in explore/DATA_CONTRACT.md.
use super::explore::{DbMeta, ProjectMeta};
use miette::{IntoDiagnostic, Result, WrapErr, bail};
use rusqlite::{Connection, OpenFlags, types::ValueRef};
use serde_json::{Map, Value, json};
use std::{collections::BTreeSet, fs, io::Write, path::Path};

mod catalog;
mod sidecars;

const PAGE: usize = 40;
const FACETS: usize = 32;
const MAX_VIEW: usize = 96 * 1024;
const MAX_BOOT: usize = 150_000;
type Rows = Vec<Value>;

struct Db {
    conn: Connection,
    names: BTreeSet<String>,
}

impl Db {
    fn open(path: &Path) -> Result<Self> {
        let conn = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY)
            .into_diagnostic()?;
        conn.execute_batch("PRAGMA query_only=ON; BEGIN")
            .into_diagnostic()?;
        let names = conn
            .prepare("SELECT name FROM sqlite_schema WHERE type IN ('table','view')")
            .into_diagnostic()?
            .query_map([], |r| r.get(0))
            .into_diagnostic()?
            .collect::<rusqlite::Result<_>>()
            .into_diagnostic()?;
        Ok(Self { conn, names })
    }

    fn has(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    // SQL comes exclusively from the catalogue. Blobs and unbounded documentation never
    // belong in a first page. Keep identifiers exact and project only short display fields.
    fn rows(&self, sql: &str) -> Result<Rows> {
        let mut st = self
            .conn
            .prepare(sql)
            .into_diagnostic()
            .wrap_err_with(|| sql.to_owned())?;
        let keys: Vec<String> = st.column_names().into_iter().map(str::to_owned).collect();
        st.query_map([], |r| {
            let mut obj = Map::new();
            for (i, key) in keys.iter().enumerate() {
                let v = match r.get_ref(i)? {
                    ValueRef::Null => Value::Null,
                    ValueRef::Integer(n) => n.into(),
                    ValueRef::Real(n) => n.into(),
                    ValueRef::Text(_) => Value::from(r.get::<_, String>(i)?),
                    ValueRef::Blob(_) => {
                        return Err(rusqlite::Error::InvalidColumnType(
                            i,
                            key.clone(),
                            rusqlite::types::Type::Blob,
                        ));
                    }
                };
                obj.insert(key.clone(), v);
            }
            Ok(Value::Object(obj))
        })
        .into_diagnostic()?
        .collect::<rusqlite::Result<Vec<_>>>()
        .into_diagnostic()
        .wrap_err_with(|| sql.to_owned())
    }

    fn count(&self, sql: &str) -> Result<u64> {
        self.conn
            .query_row(sql, [], |r| r.get::<_, i64>(0))
            .map(|count| count as u64)
            .into_diagnostic()
            .wrap_err_with(|| sql.to_owned())
    }

    fn table_count(&self, table: &str) -> Result<u64> {
        if self.has(table) {
            self.count(&format!("SELECT count(*) FROM {table}"))
        } else {
            Ok(0)
        }
    }

    fn optional_rows(&self, required: &str, sql: &str) -> Result<Rows> {
        if required.split_whitespace().all(|t| self.has(t)) {
            self.rows(sql)
        } else {
            Ok(vec![])
        }
    }

    fn dataset(
        &self,
        required: &str,
        select: &str,
        order: &str,
        facets: &[&str],
    ) -> Result<Dataset> {
        if !required.split_whitespace().all(|t| self.has(t)) {
            return Ok(Dataset::default());
        }
        let total = self.count(&format!("SELECT count(*) FROM ({select})"))?;
        let mut data = Dataset {
            total,
            rows: self.rows(&format!(
                "SELECT * FROM ({select}) ORDER BY {order} LIMIT {PAGE}"
            ))?,
            ..Default::default()
        };
        for &key in facets {
            let sql = format!(
                "SELECT {key} AS value, count(*) AS count FROM ({select}) GROUP BY {key} ORDER BY count DESC, value LIMIT {FACETS}"
            );
            data.facets.insert(key.into(), self.rows(&sql)?.into());
        }
        Ok(data)
    }
}

#[derive(Default)]
struct Dataset {
    total: u64,
    rows: Rows,
    facets: Map<String, Value>,
    series: Map<String, Value>,
}

fn bounded_rows(rows: &mut Rows, budget: usize) -> Result<()> {
    let mut used = 2;
    for (i, row) in rows.iter().enumerate() {
        used += serde_json::to_vec(row).into_diagnostic()?.len() + 1;
        if used > budget {
            rows.truncate(i);
            break;
        }
    }
    Ok(())
}

/// Pin the read transaction before hashing the published bytes. SQLite can keep newer
/// committed rows in a WAL which the static site does not serve. In that case inspect
/// a private copy of the main file in isolation, exactly as the reader will see it.
pub fn for_page(
    path: &Path,
    out: &Path,
    project: &ProjectMeta,
    rev: Option<&str>,
) -> Result<Option<DbMeta>> {
    let before = match fs::metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            remove_generated(out)?;
            return Ok(None);
        }
        result => result.into_diagnostic()?,
    };
    let live = Db::open(path)?;
    let mode: String = live
        .conn
        .query_row("PRAGMA journal_mode", [], |r| r.get(0))
        .into_diagnostic()?;
    let copy;
    let copied;
    let (db, bytes) = if mode == "wal" {
        copy = tempfile::tempdir().into_diagnostic()?;
        copied = copy.path().join("snapshot.sqlite");
        fs::copy(path, &copied).into_diagnostic()?;
        (Db::open(&copied)?, copied.as_path())
    } else {
        (live, path)
    };
    let mut meta = super::explore::database_meta(bytes)
        .into_diagnostic()?
        .ok_or_else(|| miette::miette!("database disappeared during explore"))?;
    let after = fs::metadata(path).into_diagnostic()?;
    let changed = before.len() != after.len() || before.modified().ok() != after.modified().ok();
    #[cfg(unix)]
    let changed = {
        use std::os::unix::fs::MetadataExt;
        changed || (before.dev(), before.ino()) != (after.dev(), after.ino())
    };
    if changed {
        bail!("database changed during explore; run again against the new snapshot")
    }
    meta.build_id = match generate(&db, out, &meta, project, rev) {
        Ok(build) => Some(build),
        // A standalone SQLite file can reuse a Silmaril table name with different columns.
        // Preserve the generic SQL reader when the known projections cannot be prepared.
        Err(e)
            if e.chain().any(|cause| {
                cause.to_string().starts_with("no such column:")
                    || cause.to_string().starts_with("no such table:")
            }) =>
        {
            eprintln!("note: incompatible Explorer collection schema; using SQLite directly ({e})");
            remove_generated(out)?;
            None
        }
        Err(e) => return Err(e),
    };
    Ok(Some(meta))
}

fn generate(
    db: &Db,
    out: &Path,
    meta: &DbMeta,
    project: &ProjectMeta,
    rev: Option<&str>,
) -> Result<String> {
    let local = db
        .optional_rows(
            "projects",
            "SELECT * FROM projects WHERE origin='local' ORDER BY name LIMIT 1",
        )?
        .pop()
        .unwrap_or(Value::Null);
    let is_corpus = db.has("corpus_artifacts") && !db.has("projects");
    let db_meta = if db.has("meta") {
        "meta"
    } else {
        "corpus_meta"
    };
    let schema = db
        .optional_rows(
            db_meta,
            &format!("SELECT value FROM {db_meta} WHERE key='schema'"),
        )?
        .pop();
    let corpus_rev = db
        .optional_rows(
            "corpus_meta",
            "SELECT value FROM corpus_meta WHERE key='revision'",
        )?
        .pop();
    let project_meta = json!({
        "name": local["name"].as_str().or(if is_corpus {Some("Corpus")} else {project.name.as_deref()}),
        "description": local["description"].as_str().or(project.description.as_deref()),
        "root": local["root"], "revision": rev.or(local["rev"].as_str()).or(corpus_rev.as_ref().and_then(|r|r["value"].as_str())),
        "schemaVersion": schema.as_ref().map(|s| &s["value"]), "corpusOnly": is_corpus
    });
    let summary = catalog::summary(db)?;
    let mut views = Map::new();
    let mut payloads = Vec::new();
    let mut search = Vec::new();
    let mut key_problems = BTreeSet::new();
    if let Some(root) = local["root"].as_str() {
        key_problems.insert(root);
    }
    for finding in summary["highlights"].as_array().into_iter().flatten() {
        if let Some(name) = finding["problem"].as_str() {
            key_problems.insert(name);
        }
    }
    for name in &key_problems {
        if name.len() <= 512 {
            search.push(json!({"kind":"problem","label":name,"route":"problem","arg":name}));
        }
    }
    for &(id, title, group) in catalog::VIEWS {
        let mut d = if is_corpus && !matches!(id, "corpus" | "sql") {
            Dataset::default()
        } else {
            catalog::view(db, id, out, project, &summary)?
        };
        let available = d.total > 0;
        views.insert(
            id.into(),
            json!({"title": title, "group":group, "available":available, "total":d.total}),
        );
        if !available {
            continue;
        }
        search.push(json!({"kind":"view","label":title,"route":id,"arg":""}));
        let kind = match id {
            "systems" => Some("system"),
            "languages" => Some("language"),
            "problems" => Some("problem"),
            "machines" => Some("machine"),
            _ => None,
        };
        if let Some(kind) = kind {
            for row in d.rows.iter().take(16) {
                if let Some(name) = row["name"]
                    .as_str()
                    .filter(|s| s.len() <= 512 && (kind != "problem" || !key_problems.contains(s)))
                {
                    search.push(json!({"kind":kind,"label":name,"route":kind,"arg":name}));
                }
            }
        }
        if id == "corpus" {
            for row in d.facets["target"].as_array().into_iter().flatten() {
                search.push(json!({"kind":"target","label":row["value"],"route":"corpus","arg":"","filter":{"target":row["value"]}}));
            }
        }
        bounded_rows(&mut d.rows, MAX_VIEW / 2)?;
        let payload = json!({"version":1,"id":id,"total":d.total,"rows":d.rows,"facets":d.facets,"series":d.series});
        payloads.push((id, payload));
    }
    let mut boot = json!({"version":1,"dbSha256":meta.sha256,"dbSizeBytes":meta.size,"projectMeta":project_meta,"views":views,"summary":summary,"quickSearch":search});
    // Sidecars and documentation can change independently of the SQLite file.
    let mut digest = blake3::Hasher::new();
    digest.update(&serde_json::to_vec(&boot).into_diagnostic()?);
    for (_, data) in &payloads {
        digest.update(&serde_json::to_vec(data).into_diagnostic()?);
    }
    let build = digest.finalize().to_hex().to_string();
    boot["buildId"] = json!(build);
    boot["generatedAt"] = db
        .conn
        .query_row("SELECT strftime('%Y-%m-%dT%H:%M:%fZ','now')", [], |r| {
            r.get::<_, String>(0)
        })
        .into_diagnostic()?
        .into();
    let bootstrap = serde_json::to_vec(&boot).into_diagnostic()?;
    if bootstrap.len() > MAX_BOOT {
        bail!("Explorer bootstrap exceeds {MAX_BOOT} bytes")
    }
    let dir = out.join("data");
    let pages = dir.join("views");
    for d in [&dir, &pages] {
        super::explore::ensure_no_symlink_ancestors(d).into_diagnostic()?;
        fs::create_dir_all(d).into_diagnostic()?;
    }
    let mut files = Vec::new();
    for (id, mut payload) in payloads {
        payload["buildId"] = json!(build);
        let bytes = serde_json::to_vec(&payload).into_diagnostic()?;
        if bytes.len() > MAX_VIEW {
            bail!("Explorer {id} shard exceeds {MAX_VIEW} bytes")
        }
        files.push((pages.join(format!("{id}.json")), bytes));
    }
    files.push((dir.join("bootstrap.json"), bootstrap));
    // Check *all* collisions before replacing any asset. Remove obsolete generated
    // views on rebuild, keeping user files elsewhere under the generic data/ directory.
    let mut obsolete = Vec::new();
    for &(id, _, _) in catalog::VIEWS {
        let name = pages.join(format!("{id}.json"));
        if views[id]["available"] == true {
            validate_destination(&name, Some(id))?;
        } else if owned_file(&name, Some(id))? {
            obsolete.push(name);
        }
    }
    validate_destination(&dir.join("bootstrap.json"), None)?;
    for (name, bytes) in &files {
        publish(name, bytes)?;
    }
    for name in obsolete {
        fs::remove_file(name).into_diagnostic()?;
    }
    Ok(build)
}

// serde_json reads one byte at a time. Buffer both packaged sidecars (including
// the multi-MiB WAST report) and existing shards checked on rebuild.
fn json_reader(path: &Path) -> Result<std::io::BufReader<fs::File>> {
    Ok(std::io::BufReader::new(
        fs::File::open(path).into_diagnostic()?,
    ))
}

fn owned_file(path: &Path, id: Option<&str>) -> Result<bool> {
    let meta = match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        other => other.into_diagnostic()?,
    };
    if !meta.is_file() || meta.len() > MAX_BOOT as u64 {
        return Ok(false);
    }
    let Ok(old) = serde_json::from_reader::<_, Value>(json_reader(path)?) else {
        return Ok(false);
    };
    Ok(old["version"] == 1
        && old["buildId"]
            .as_str()
            .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()))
        && match id {
            Some(id) => old["id"] == id && old["rows"].is_array(),
            None => old["views"].is_object() && old["dbSha256"].is_string(),
        })
}

fn validate_destination(path: &Path, id: Option<&str>) -> Result<()> {
    if fs::symlink_metadata(path).is_ok() && !owned_file(path, id)? {
        bail!("refusing to overwrite unrelated {}", path.display())
    }
    Ok(())
}

// A page rebuilt without its default database must not publish the previous project's data.
fn remove_generated(out: &Path) -> Result<()> {
    let dir = out.join("data");
    // Without an owned manifest there is nothing here to maintain.
    if !fs::symlink_metadata(&dir).is_ok_and(|m| m.is_dir()) {
        return Ok(());
    }
    let manifest = dir.join("bootstrap.json");
    if !owned_file(&manifest, None)? {
        return Ok(());
    }
    let pages = dir.join("views");
    super::explore::ensure_no_symlink_ancestors(&pages).into_diagnostic()?;
    for &(id, _, _) in catalog::VIEWS {
        let path = pages.join(format!("{id}.json"));
        if owned_file(&path, Some(id))? {
            fs::remove_file(path).into_diagnostic()?;
        }
    }
    fs::remove_file(manifest).into_diagnostic()?;
    Ok(())
}

fn publish(dest: &Path, bytes: &[u8]) -> Result<()> {
    let dir = dest.parent().expect("generated asset has a directory");
    let mut temp = tempfile::NamedTempFile::new_in(dir).into_diagnostic()?;
    temp.write_all(bytes).into_diagnostic()?;
    // Static web servers may run under another UID; NamedTempFile defaults to 0600.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        temp.as_file()
            .set_permissions(fs::Permissions::from_mode(0o644))
            .into_diagnostic()?;
    }
    temp.persist(dest).into_diagnostic()?;
    Ok(())
}

#[cfg(test)]
mod tests;

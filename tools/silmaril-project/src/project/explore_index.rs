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

pub fn generate(
    path: &Path,
    out: &Path,
    meta: &DbMeta,
    project: &ProjectMeta,
    rev: Option<&str>,
) -> Result<String> {
    let db = Db::open(path)?;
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
    let summary = catalog::summary(&db)?;
    let mut views = Map::new();
    let mut payloads = Vec::new();
    let mut search = Vec::new();
    for &(id, title, group) in catalog::VIEWS {
        let mut d = if is_corpus && !matches!(id, "corpus" | "sql" | "schema") {
            Dataset::default()
        } else {
            catalog::view(&db, id, out, project, &summary)?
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
                if let Some(name) = row["name"].as_str().filter(|s| s.len() <= 512) {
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
        if validate_destination(&name, Some(id))?
            && !views[id]["available"].as_bool().unwrap_or(false)
        {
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

fn validate_destination(path: &Path, id: Option<&str>) -> Result<bool> {
    let meta = match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        other => other.into_diagnostic()?,
    };
    if !meta.is_file() || meta.len() > MAX_BOOT as u64 {
        bail!("refusing to replace {}", path.display())
    }
    let old: Value =
        serde_json::from_reader(fs::File::open(path).into_diagnostic()?).into_diagnostic()?;
    let ours = old["version"] == 1
        && old["buildId"]
            .as_str()
            .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()))
        && match id {
            Some(id) => old["id"] == id && old["rows"].is_array(),
            None => old["views"].is_object() && old["dbSha256"].is_string(),
        };
    if !ours {
        bail!("refusing to overwrite unrelated {}", path.display())
    }
    Ok(true)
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

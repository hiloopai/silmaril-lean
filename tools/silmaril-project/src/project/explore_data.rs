//! Precomputed data for the explorer (`explore-data/` next to the page).
//!
//! `sil project explore` has the whole database in front of it, so it answers here what the page
//! would otherwise have to read over HTTP before it can draw anything:
//!
//! - `bootstrap.json`: the database's identity (size, SHA-256 and its 100-byte SQLite header),
//!   its schema version, every table and view with its columns (tables with their row counts),
//!   its indexes, the project and meta rows, and the complete name lists of the small registries
//!   (values, formats, machines, artifacts) the page links;
//! - `problems.json`: every problem, columnar, with what the status semantics read (kind, arity,
//!   expectation, summary, verdict, established statuses, markings) and the title, module and
//!   detachment the lists show;
//! - `q/<view>.json`: the results of the queries a view's first rendering runs
//!   (`explore/hot-queries.json`, recorded from the page by `tests/explore/record-hot-queries.mjs`).
//!
//! The page uses these only for the database they describe: it reads the served file's first 100
//! bytes and its length (one Range request, made anyway to open it) and compares them with
//! `bootstrap.json`. For any other file (a `?db=` URL, a chosen file, a rebuilt database) it reads
//! everything from SQLite as before. A result here is what SQLite returns for the same statement
//! on the same bytes; nothing is derived that the page would not compute itself.

use std::collections::BTreeMap;
use std::path::Path;

use rusqlite::types::ValueRef;
use rusqlite::{Connection, OpenFlags};
use serde_json::{Map, Value, json};

/// The directory next to the page.
pub const DATA_DIR: &str = "explore-data";
/// `bootstrap.json`'s format.
pub const FORMAT: &str = "silmaril.explore-data.v1";
/// The recorded first-rendering queries of the views (see the module documentation).
pub const HOT_QUERIES: &str = include_str!("explore/hot-queries.json");

/// Problems indexed at most (a larger project gets no `problems.json`; the page reads SQLite).
const MAX_PROBLEMS: i64 = 250_000;
/// A registry whose names are listed in full (larger ones are looked up by the page).
const MAX_NAMES: i64 = 20_000;
/// One query's result at most, serialized; a larger one is left to the page.
const MAX_RESULT_BYTES: usize = 4 << 20;
/// One view's results at most, serialized.
const MAX_VIEW_BYTES: usize = 12 << 20;

/// The files to write under `explore-data/` (relative paths and bytes) and notes for the user.
#[derive(Debug, Default)]
pub struct Precomputed {
    pub files: Vec<(String, Vec<u8>)>,
    pub notes: Vec<String>,
}

/// Files next to the page that views read (written by other tools, e.g. `make pages`): the page
/// lists a view only when what it reads is there. Missing at generation time means missing.
pub const SIDECARS: &[&str] = &[
    "compiler/integration.json",
    "compiler-artifacts/index.json",
    "elf/index.json",
    "elf/sqlelf/index.json",
    "wasm/index.json",
    "wast/report.json",
    "containers-examples.json",
    "component-tests/report.json",
    "acceptor-runs.json",
    "named-logic.json",
];

/// What the page knows about the database file it was generated for.
pub struct DbIdentity<'a> {
    /// The URL the page opens it at, relative to the page.
    pub url: &'a str,
    pub size: u64,
    pub sha256: &'a str,
    /// The file's first 100 bytes (the SQLite header).
    pub header: &'a [u8],
}

fn json_bytes(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).expect("JSON value serializes")
}

/// A SQLite value as the page's sql.js returns it, in JSON: integers and reals as numbers (a
/// non-finite real as null), text as a string, a blob as `{"$blob": "<base64>"}`.
fn cell(v: ValueRef<'_>) -> Value {
    match v {
        ValueRef::Null => Value::Null,
        ValueRef::Integer(i) => json!(i),
        ValueRef::Real(f) => serde_json::Number::from_f64(f).map_or(Value::Null, Value::Number),
        ValueRef::Text(t) => Value::String(String::from_utf8_lossy(t).into_owned()),
        ValueRef::Blob(b) => json!({ "$blob": data_encoding::BASE64.encode(b) }),
    }
}

/// The parameters of a recorded query, as SQLite values.
fn param(v: &Value) -> Option<rusqlite::types::Value> {
    use rusqlite::types::Value as V;
    Some(match v {
        Value::Null => V::Null,
        Value::Bool(b) => V::Integer(i64::from(*b)),
        Value::Number(n) => n
            .as_i64()
            .map(V::Integer)
            .or_else(|| n.as_f64().map(V::Real))?,
        Value::String(s) => V::Text(s.clone()),
        _ => return None,
    })
}

/// The columns and rows of a read-only statement, or why it was not run.
fn run(
    conn: &Connection,
    sql: &str,
    params: &[Value],
) -> Result<(Vec<String>, Vec<Vec<Value>>), String> {
    let mut stmt = conn.prepare(sql).map_err(|e| e.to_string())?;
    if !stmt.readonly() {
        return Err("not a read-only statement".into());
    }
    let params: Vec<rusqlite::types::Value> = params
        .iter()
        .map(param)
        .collect::<Option<_>>()
        .ok_or("a parameter is not a scalar")?;
    let columns: Vec<String> = stmt.column_names().iter().map(|c| c.to_string()).collect();
    let n = columns.len();
    let mut rows = stmt
        .query(rusqlite::params_from_iter(params.iter()))
        .map_err(|e| e.to_string())?;
    let mut out = Vec::new();
    while let Some(row) = rows.next().map_err(|e| e.to_string())? {
        out.push(
            (0..n)
                .map(|i| row.get_ref(i).map(cell).unwrap_or(Value::Null))
                .collect(),
        );
    }
    Ok((columns, out))
}

/// Rows as JSON objects (the page's `query` result shape).
fn objects(conn: &Connection, sql: &str) -> Vec<Value> {
    run(conn, sql, &[]).map_or_else(
        |_| Vec::new(),
        |(cols, rows)| {
            rows.into_iter()
                .map(|r| Value::Object(cols.iter().cloned().zip(r).collect::<Map<_, _>>()))
                .collect()
        },
    )
}

fn count(conn: &Connection, table: &str) -> Option<i64> {
    let quoted = format!("\"{}\"", table.replace('"', "\"\""));
    conn.query_row(&format!("SELECT count(*) FROM {quoted}"), [], |r| r.get(0))
        .ok()
}

fn strings(conn: &Connection, sql: &str) -> Vec<String> {
    run(conn, sql, &[]).map_or_else(
        |_| Vec::new(),
        |(_, rows)| {
            rows.into_iter()
                .filter_map(|r| match r.into_iter().next() {
                    Some(Value::String(s)) => Some(s),
                    _ => None,
                })
                .collect()
        },
    )
}

/// Dictionary-encode a column: `{"dict": [values…], "idx": [index or -1 for null…]}`.
fn dict_column(values: impl IntoIterator<Item = Option<String>>) -> Value {
    let mut dict: Vec<String> = Vec::new();
    let mut at: BTreeMap<String, i64> = BTreeMap::new();
    let idx: Vec<i64> = values
        .into_iter()
        .map(|v| match v {
            None => -1,
            Some(s) => *at.entry(s.clone()).or_insert_with(|| {
                dict.push(s);
                dict.len() as i64 - 1
            }),
        })
        .collect();
    json!({ "dict": dict, "idx": idx })
}

/// Sorted names as `[shared prefix length with the previous name (in UTF-16 units), rest]`.
fn front_coded(names: &[String]) -> Value {
    let mut prev: Vec<u16> = Vec::new();
    let out: Vec<Value> = names
        .iter()
        .map(|n| {
            let cur: Vec<u16> = n.encode_utf16().collect();
            let k = prev.iter().zip(&cur).take_while(|(a, b)| a == b).count();
            let rest = String::from_utf16_lossy(&cur[k..]);
            prev = cur;
            json!([k, rest])
        })
        .collect();
    Value::Array(out)
}

/// `problems.json`, or None when the database has no (or too many) problems.
fn problems_shard(conn: &Connection, has: &dyn Fn(&str) -> bool) -> Option<Value> {
    if !has("problems") || count(conn, "problems")? > MAX_PROBLEMS {
        return None;
    }
    // The same statements, in the same order, as the page's `problemIndex` (table.js).
    let (_, rows) = run(
        conn,
        "SELECT name, kind, arity, expect, detached, title, module FROM problems ORDER BY name",
        &[],
    )
    .ok()?;
    let text = |v: &Value| v.as_str().map(String::from);
    let names: Vec<String> = rows.iter().filter_map(|r| text(&r[0])).collect();
    if names.len() != rows.len() {
        return None;
    }
    let at: BTreeMap<&str, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    let n = names.len();
    let mut summary: Vec<Option<String>> = vec![None; n];
    let mut verdict: Vec<Option<String>> = vec![None; n];
    let mut tier: Vec<Option<String>> = vec![None; n];
    if has("summary") {
        for r in run(
            conn,
            "SELECT problem, summary, verdict, tier FROM summary",
            &[],
        )
        .map(|x| x.1)
        .unwrap_or_default()
        {
            if let Some(&i) = r[0].as_str().and_then(|p| at.get(p)) {
                summary[i] = text(&r[1]);
                verdict[i] = text(&r[2]);
                tier[i] = text(&r[3]);
            }
        }
    }
    let mut established: Vec<Vec<String>> = vec![Vec::new(); n];
    if has("statuses") {
        for r in run(conn, "SELECT problem, status FROM statuses", &[])
            .map(|x| x.1)
            .unwrap_or_default()
        {
            if let (Some(&i), Some(s)) = (r[0].as_str().and_then(|p| at.get(p)), text(&r[1])) {
                established[i].push(s);
            }
        }
    }
    let marking = |sql: &str, table: &str| -> Vec<Option<String>> {
        let mut out = vec![None; n];
        if has(table) {
            for r in run(conn, sql, &[]).map(|x| x.1).unwrap_or_default() {
                if let Some(&i) = r[0].as_str().and_then(|p| at.get(p)) {
                    out[i] = text(&r[1]);
                }
            }
        }
        out
    };
    let deprecated = marking(
        "SELECT problem, via_kind FROM deprecated_problems",
        "deprecated_problems",
    );
    let finding = marking("SELECT problem, classification FROM findings", "findings");
    let mut expected_open: Vec<Value> = Vec::new();
    if has("expected_open") {
        for r in run(conn, "SELECT problem, reason, note FROM expected_open", &[])
            .map(|x| x.1)
            .unwrap_or_default()
        {
            if let Some(&i) = r[0].as_str().and_then(|p| at.get(p)) {
                expected_open.push(json!([i, r[1], r[2]]));
            }
        }
    }
    let status_dict = {
        let mut d: Vec<String> = Vec::new();
        for s in established.iter().flatten() {
            if !d.contains(s) {
                d.push(s.clone());
            }
        }
        d
    };
    let est: Vec<Value> = established
        .iter()
        .map(|l| {
            json!(
                l.iter()
                    .map(|s| status_dict.iter().position(|d| d == s).unwrap_or(0))
                    .collect::<Vec<_>>()
            )
        })
        .collect();
    Some(json!({
        "format": "silmaril.explore-problems.v1",
        "n": n,
        "names": front_coded(&names),
        "kind": dict_column(rows.iter().map(|r| text(&r[1]))),
        "arity": rows.iter().map(|r| r[2].clone()).collect::<Vec<_>>(),
        "expect": dict_column(rows.iter().map(|r| text(&r[3]))),
        "detached": rows.iter().map(|r| r[4].clone()).collect::<Vec<_>>(),
        "title": rows.iter().map(|r| r[5].clone()).collect::<Vec<_>>(),
        "module": dict_column(rows.iter().map(|r| text(&r[6]))),
        "summary": dict_column(summary),
        "verdict": dict_column(verdict),
        "tier": dict_column(tier),
        "statusDict": status_dict,
        "established": est,
        "deprecated": dict_column(deprecated),
        "finding": dict_column(finding),
        "expectedOpen": expected_open,
    }))
}

/// A file name for a recorded route key: `[a-z0-9-]` and a short digest of the key.
fn route_file(key: &str) -> String {
    let stem: String = key
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_lowercase()
            } else {
                '-'
            }
        })
        .take(48)
        .collect();
    let digest = blake3::hash(key.as_bytes()).to_hex();
    format!("q/{}-{}.json", stem.trim_matches('-'), &digest[..10])
}

/// The recorded queries of each view, run on this database (see [`HOT_QUERIES`]).
fn hot_queries(
    conn: &Connection,
    manifest: &Value,
    notes: &mut Vec<String>,
) -> Vec<(String, String, Value)> {
    let Some(views) = manifest.get("views").and_then(Value::as_object) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (key, entries) in views {
        let mut kept = Vec::new();
        let mut bytes = 0usize;
        for e in entries.as_array().into_iter().flatten() {
            let (Some(kind), Some(sql)) = (
                e.get("kind").and_then(Value::as_str),
                e.get("sql").and_then(Value::as_str),
            ) else {
                continue;
            };
            let params = e
                .get("params")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            let (columns, rows) = match run(conn, sql, &params) {
                Ok(r) => r,
                // A statement for tables this database does not have: the page runs it itself.
                Err(_) => continue,
            };
            let entry = json!({ "kind": kind, "sql": sql, "params": params, "columns": columns, "rows": rows });
            let size = json_bytes(&entry).len();
            if size > MAX_RESULT_BYTES || bytes + size > MAX_VIEW_BYTES {
                notes.push(format!(
                    "explore-data: left a {} kB result of {key} to the page",
                    size / 1000
                ));
                continue;
            }
            bytes += size;
            kept.push(entry);
        }
        if !kept.is_empty() {
            out.push((
                key.clone(),
                route_file(key),
                json!({ "format": "silmaril.explore-queries.v1", "entries": kept }),
            ));
        }
    }
    out
}

/// Precompute `explore-data/` for the database at `db_path`, which the page opens at `db.url`.
pub fn precompute(
    db_path: &Path,
    db: &DbIdentity<'_>,
    manifest: &str,
    site: Option<&Path>,
) -> Result<Precomputed, String> {
    let conn = Connection::open_with_flags(
        db_path,
        OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
    )
    .map_err(|e| format!("{}: {e}", db_path.display()))?;
    let mut notes = Vec::new();
    let objs = run(
        &conn,
        "SELECT name, type FROM sqlite_master WHERE type IN ('table', 'view') ORDER BY name",
        &[],
    )
    .map_err(|e| format!("{}: {e}", db_path.display()))?
    .1;
    let names: std::collections::BTreeSet<String> = objs
        .iter()
        .filter_map(|r| r[0].as_str().map(String::from))
        .collect();
    let has = |t: &str| names.contains(t);
    let mut objects_json = Vec::new();
    for r in &objs {
        let (Some(name), Some(ty)) = (r[0].as_str(), r[1].as_str()) else {
            continue;
        };
        let columns = strings(
            &conn,
            &format!(
                "SELECT name FROM pragma_table_info('{}')",
                name.replace('\'', "''")
            ),
        );
        let rows = (ty == "table").then(|| count(&conn, name)).flatten();
        objects_json.push(json!({ "name": name, "type": ty, "rows": rows, "columns": columns }));
    }
    let indexes = strings(
        &conn,
        "SELECT name FROM sqlite_master WHERE type = 'index' ORDER BY name",
    );
    let schema = if has("meta") {
        strings(&conn, "SELECT value FROM meta WHERE key = 'schema'")
    } else if has("corpus_meta") {
        strings(&conn, "SELECT value FROM corpus_meta WHERE key = 'schema'")
    } else {
        Vec::new()
    }
    .into_iter()
    .next();
    let small = |table: &str| has(table) && count(&conn, table).is_some_and(|c| c <= MAX_NAMES);
    let mut name_lists = Map::new();
    for (kind, table, sql) in [
        (
            "value",
            "value_defs",
            "SELECT name FROM value_defs ORDER BY name",
        ),
        (
            "format",
            "formats",
            "SELECT name FROM formats ORDER BY name",
        ),
        (
            "machine",
            "machines",
            "SELECT name FROM machines ORDER BY name",
        ),
        (
            "artifact",
            "artifacts",
            "SELECT cid FROM artifacts UNION SELECT sid FROM artifacts ORDER BY 1",
        ),
    ] {
        if small(table) {
            name_lists.insert(kind.into(), json!(strings(&conn, sql)));
        }
    }

    let mut files = Vec::new();
    let mut shards = Map::new();
    if let Some(p) = problems_shard(&conn, &has) {
        files.push(("problems.json".to_string(), json_bytes(&p)));
        shards.insert("problems".into(), json!("problems.json"));
    }
    let manifest: Value =
        serde_json::from_str(manifest).map_err(|e| format!("hot-queries.json: {e}"))?;
    let mut queries = Map::new();
    for (key, file, body) in hot_queries(&conn, &manifest, &mut notes) {
        files.push((file.clone(), json_bytes(&body)));
        queries.insert(key, json!(file));
    }
    shards.insert("queries".into(), Value::Object(queries));
    let bootstrap = json!({
        "format": FORMAT,
        "db": {
            "url": db.url,
            "size": db.size,
            "sha256": db.sha256,
            "header": data_encoding::BASE64.encode(db.header),
        },
        "schema": schema,
        "objects": objects_json,
        "indexes": indexes,
        "projects": if has("projects") { objects(&conn, "SELECT * FROM projects ORDER BY origin DESC, name LIMIT 50") } else { Vec::new() },
        "meta": if has("meta") { objects(&conn, "SELECT * FROM meta LIMIT 100") } else { Vec::new() },
        "names": name_lists,
        "sidecars": site.map_or(Value::Null, |dir| Value::Object(
            SIDECARS.iter().map(|f| (f.to_string(), json!(dir.join(f).is_file()))).collect(),
        )),
        "shards": shards,
    });
    files.insert(0, ("bootstrap.json".to_string(), json_bytes(&bootstrap)));
    Ok(Precomputed { files, notes })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn db(sql: &str) -> (tempfile::TempDir, std::path::PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("t.sqlite");
        let c = Connection::open(&path).unwrap();
        c.execute_batch(sql).unwrap();
        drop(c);
        (dir, path)
    }

    fn id(header: &[u8]) -> DbIdentity<'_> {
        DbIdentity {
            url: "project.sqlite",
            size: 3,
            sha256: "ab",
            header,
        }
    }

    #[test]
    fn front_coding_round_trips_in_utf16_units() {
        let names = ["a.b", "a.bc", "a.β", "a.β.x", "b"].map(String::from);
        let coded = front_coded(&names);
        let mut prev: Vec<u16> = Vec::new();
        for (n, c) in names.iter().zip(coded.as_array().unwrap()) {
            let k = c[0].as_u64().unwrap() as usize;
            let mut cur = prev[..k].to_vec();
            cur.extend(c[1].as_str().unwrap().encode_utf16());
            assert_eq!(&String::from_utf16(&cur).unwrap(), n);
            prev = cur;
        }
    }

    #[test]
    fn problems_bootstrap_and_recorded_queries() {
        let (_d, path) = db(
            "CREATE TABLE problems (name TEXT PRIMARY KEY, kind TEXT, arity INTEGER, expect TEXT, detached INTEGER, title TEXT, module TEXT);
             CREATE TABLE summary (problem TEXT PRIMARY KEY, summary TEXT, verdict TEXT, tier TEXT);
             CREATE TABLE statuses (problem TEXT, status TEXT);
             CREATE TABLE meta (key TEXT, value TEXT);
             CREATE TABLE blobs (b BLOB);
             INSERT INTO meta VALUES ('schema', 'silmaril.project-db.v0.1');
             INSERT INTO problems VALUES ('p.b', 'prop', 0, 'THM', 0, 'B', 'M'), ('p.a', 'prop', 1, NULL, 1, NULL, 'M'), ('g', 'group', NULL, NULL, 0, 'G', 'N');
             INSERT INTO summary VALUES ('p.b', 'THM', 'holds', 'kernel');
             INSERT INTO statuses VALUES ('p.b', 'THM'), ('p.b', 'SAT');
             INSERT INTO blobs VALUES (x'00ff');",
        );
        let manifest = r#"{"views": {"summary": [
            {"kind": "query", "sql": "SELECT name FROM problems WHERE name = ?", "params": ["p.a"]},
            {"kind": "query", "sql": "SELECT * FROM missing_table", "params": []},
            {"kind": "query", "sql": "DELETE FROM problems", "params": []},
            {"kind": "exec", "sql": "SELECT b FROM blobs", "params": []}]}}"#;
        std::fs::create_dir_all(_d.path().join("wasm")).unwrap();
        std::fs::write(_d.path().join("wasm/index.json"), "{}").unwrap();
        let out = precompute(&path, &id(b"SQLite format 3\0"), manifest, Some(_d.path())).unwrap();
        let file = |n: &str| -> Value {
            serde_json::from_slice(&out.files.iter().find(|(f, _)| f == n).unwrap().1).unwrap()
        };
        let boot = file("bootstrap.json");
        assert_eq!(boot["format"], FORMAT);
        assert_eq!(boot["schema"], "silmaril.project-db.v0.1");
        assert_eq!(boot["sidecars"]["wasm/index.json"], true);
        assert_eq!(boot["sidecars"]["wast/report.json"], false);
        assert_eq!(boot["db"]["header"], "U1FMaXRlIGZvcm1hdCAzAA==");
        let problems = boot["objects"]
            .as_array()
            .unwrap()
            .iter()
            .find(|o| o["name"] == "problems")
            .unwrap();
        assert_eq!(problems["rows"], 3);
        assert_eq!(problems["columns"][0], "name");
        let p = file("problems.json");
        assert_eq!(p["n"], 3);
        // ORDER BY name: g, p.a, p.b
        assert_eq!(p["names"], json!([[0, "g"], [0, "p.a"], [2, "b"]]));
        assert_eq!(p["summary"]["idx"], json!([-1, -1, 0]));
        assert_eq!(p["established"], json!([[], [], [0, 1]]));
        assert_eq!(p["statusDict"], json!(["THM", "SAT"]));
        let q = &boot["shards"]["queries"]["summary"];
        let qf = file(q.as_str().unwrap());
        let entries = qf["entries"].as_array().unwrap();
        // the missing table and the write are left out
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0]["rows"], json!([["p.a"]]));
        assert_eq!(entries[1]["rows"], json!([[{"$blob": "AP8="}]]));
    }
}

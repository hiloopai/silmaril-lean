//! The SQLite catalogue (rusqlite, bundled), and the shared index built from
//! it.
//!
//! Schema 5 (`PRAGMA user_version = 5`). Version 4 upgrades by dropping the
//! source digest and its index. Each trace has one row: its current snapshot
//! (the *head*) and that snapshot's files. Earlier snapshots stay in the CAS,
//! reachable through `prev`.
//! - `traces(trace_id TEXT PRIMARY KEY, cid, prev, kind, harness,
//!   session_id, parent_session_id, task_name, trial_name, agent, models,
//!   cwd, repo, branch, machine, author, started_at, ended_at, input_tokens,
//!   cached_tokens, cache_write_tokens, output_tokens, files, bytes,
//!   scrubbed_instances, scrubbed_unique, scrub_kinds, source_path,
//!   updated_at, meta) WITHOUT ROWID`. `cid` is the head snapshot record's CID;
//!   `meta` is the record's harness object (`harbor`, `claude` or `codex`)
//!   as JSON, queryable with `json_extract` and, for Harbor, through the
//!   `harbor_runs` view (typed columns; rewards and costs as REAL);
//!   `updated_at` is when the head last moved; `models` and `scrub_kinds` are
//!   comma-separated. Indexed on `cid`, `started_at`, `ended_at`,
//!   `updated_at`, `task_name` and the Harbor experiment.
//! - `files(trace_id, path, cid, bytes, role, mtime, source_bytes, scrub,
//!   PRIMARY KEY(trace_id, path)) WITHOUT ROWID`: the head's files (`cid` is
//!   the raw blob CID, `bytes` its size), indexed on `cid`. The first six
//!   columns are derived from the record's `files`. `source_bytes` (the
//!   unscrubbed size on disk), `scrub` (that file's scrub counts, see
//!   [`format_scrub`]) let ingest skip files whose
//!   mtime and size are unchanged; NULL means unknown, so the file is
//!   re-read.
//! - Local catalogue only, never in the shared index: `published(trace_id
//!   PRIMARY KEY, cid) WITHOUT ROWID`, the head last pushed to the shared
//!   index, which is how publishing knows what this machine changed.

use super::snapshot::{Entry, ScrubTotals, Trace};
use crate::cas::{
    cid::{Cid, Codec},
    scrub::Scrubber,
};
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};
use rusqlite::backup::{Backup, StepResult};
use rusqlite::types::ValueRef;
use rusqlite::{Connection, MAIN_DB, OpenFlags, OptionalExtension, TransactionBehavior, params};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

pub const SCHEMA_VERSION: i64 = 5;
const LEGACY_SCHEMA_VERSION: i64 = 4;

/// Every `traces` column, in order (shared by inserts, upserts and the
/// merge).
const TRACE_COLS: &str = "trace_id, cid, prev, kind, harness, session_id, parent_session_id, \
     task_name, trial_name, agent, models, cwd, repo, branch, machine, author, started_at, \
     ended_at, input_tokens, cached_tokens, cache_write_tokens, output_tokens, files, bytes, \
     scrubbed_instances, scrubbed_unique, scrub_kinds, source_path, updated_at, meta";

const FILE_COLS: &str = "trace_id, path, cid, bytes, role, mtime, source_bytes, scrub";

const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS traces (
    trace_id TEXT PRIMARY KEY,
    cid TEXT NOT NULL,
    prev TEXT,
    kind TEXT NOT NULL,
    harness TEXT NOT NULL,
    session_id TEXT,
    parent_session_id TEXT,
    task_name TEXT,
    trial_name TEXT,
    agent TEXT,
    models TEXT,
    cwd TEXT,
    repo TEXT,
    branch TEXT,
    machine TEXT,
    author TEXT,
    started_at TEXT,
    ended_at TEXT,
    input_tokens INTEGER,
    cached_tokens INTEGER,
    cache_write_tokens INTEGER,
    output_tokens INTEGER,
    files INTEGER NOT NULL,
    bytes INTEGER NOT NULL,
    scrubbed_instances INTEGER NOT NULL,
    scrubbed_unique INTEGER NOT NULL,
    scrub_kinds TEXT,
    source_path TEXT,
    updated_at TEXT NOT NULL,
    meta TEXT
) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS traces_cid ON traces(cid);
CREATE INDEX IF NOT EXISTS traces_started ON traces(started_at);
CREATE INDEX IF NOT EXISTS traces_ended ON traces(ended_at);
CREATE INDEX IF NOT EXISTS traces_updated ON traces(updated_at);
CREATE INDEX IF NOT EXISTS traces_task ON traces(task_name);
CREATE INDEX IF NOT EXISTS traces_experiment ON traces(json_extract(meta, '$.experiment'));
CREATE TABLE IF NOT EXISTS files (
    trace_id TEXT NOT NULL,
    path TEXT NOT NULL,
    cid TEXT NOT NULL,
    bytes INTEGER NOT NULL,
    role TEXT,
    mtime TEXT,
    source_bytes INTEGER,
    scrub TEXT,
    PRIMARY KEY (trace_id, path)
) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS files_cid ON files(cid);
CREATE VIEW IF NOT EXISTS harbor_runs AS
SELECT trace_id, kind, cid,
    json_extract(meta, '$.experiment') AS experiment,
    json_extract(meta, '$.run') AS run,
    json_extract(meta, '$.label') AS label,
    task_name AS task, agent, models,
    json_extract(meta, '$.provider') AS provider,
    json_extract(meta, '$.effort') AS effort,
    json_extract(meta, '$.guided') AS guided,
    json_extract(meta, '$.repetition') AS repetition,
    CAST(json_extract(meta, '$.reward') AS REAL) AS reward,
    json_extract(meta, '$.success') AS success,
    json_extract(meta, '$.criterionMet') AS criterion_met,
    json_extract(meta, '$.trialStatus') AS trial_status,
    json_extract(meta, '$.workerState') AS worker_state,
    CAST(json_extract(meta, '$.estimatedCostUsd') AS REAL) AS estimated_cost_usd,
    CAST(json_extract(meta, '$.actualCostUsd') AS REAL) AS actual_cost_usd,
    json_extract(meta, '$.sourceCommit') AS source_commit,
    json_extract(meta, '$.sourceDirty') AS source_dirty,
    json_extract(meta, '$.box') AS box,
    json_extract(meta, '$.manifest.files') AS manifest_files,
    json_extract(meta, '$.manifest.verified') AS manifest_verified,
    json_extract(meta, '$.manifest.mismatched') AS manifest_mismatched,
    json_extract(meta, '$.manifest.missing') AS manifest_missing,
    started_at, ended_at, input_tokens, cached_tokens, cache_write_tokens, output_tokens,
    files, bytes
FROM traces WHERE harness = 'harbor';
";

const LOCAL_SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS published (
    trace_id TEXT PRIMARY KEY,
    cid TEXT NOT NULL
) WITHOUT ROWID;
";

pub struct Catalog {
    conn: Connection,
}

/// `$XDG_DATA_HOME/silmaril/traces.sqlite` or `~/.local/share/...`.
pub fn default_path() -> Option<PathBuf> {
    let data = env::var_os("XDG_DATA_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".local/share")))?;
    Some(data.join("silmaril").join("traces.sqlite"))
}

/// SQLite integers are signed; clamp (sizes and counts never get near this).
fn sql_int(n: u64) -> i64 {
    i64::try_from(n).unwrap_or(i64::MAX)
}

/// A harness metadata object as compact JSON (DAG-JSON, keys sorted), or
/// NULL when empty.
pub fn meta_json(meta: &BTreeMap<String, crate::cas::dagcbor::Value>) -> Option<String> {
    (!meta.is_empty()).then(|| {
        crate::cas::dagcbor::to_json(&crate::cas::dagcbor::Value::Map(meta.clone())).to_string()
    })
}

fn parse_cid(text: &str) -> Result<Cid> {
    Cid::parse(text).map_err(|e| miette!("catalogue holds an invalid CID {text:?}: {e}"))
}

/// What a publish did to the shared index.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct MergeReport {
    /// Traces new to the index.
    pub inserted: usize,
    /// Traces whose index head was our previous head, now moved to ours.
    pub updated: usize,
    /// Changed traces the index already had at our head.
    pub already: usize,
    /// `(trace_id, index head, our head)` for traces someone else moved:
    /// left as the index has them.
    pub conflicts: Vec<(String, String, String)>,
    /// `(trace_id, cid)` to mark published once the index is uploaded.
    pub applied: Vec<(String, String)>,
}

impl MergeReport {
    /// Whether the index file changed.
    pub fn wrote(&self) -> bool {
        self.inserted + self.updated > 0
    }
}

/// One file row of the index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileRow {
    pub path: String,
    pub cid: String,
    pub bytes: i64,
    pub role: Option<String>,
    pub mtime: Option<String>,
}

/// What ingest knows about a file's source, besides its blob: the size on
/// disk before scrubbing, and that file's scrub counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileSource {
    pub bytes: u64,
    /// [`format_scrub`] of the file's report.
    pub scrub: String,
}

/// A catalogued file, for skipping unchanged files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedFile {
    pub cid: Cid,
    pub bytes: u64,
    pub mtime: Option<String>,
    pub source: Option<FileSource>,
}

/// `kind:instances:unique` per kind, comma-separated, kinds sorted; empty
/// when nothing was scrubbed.
pub fn format_scrub(report: &crate::cas::scrub::Report) -> String {
    report
        .by_kind
        .iter()
        .map(|(k, (i, u))| format!("{k}:{i}:{u}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// Inverse of [`format_scrub`]; `None` if malformed.
pub fn parse_scrub(text: &str) -> Option<crate::cas::scrub::Report> {
    let mut report = crate::cas::scrub::Report::default();
    if text.is_empty() {
        return Some(report);
    }
    for part in text.split(',') {
        let mut it = part.rsplitn(3, ':');
        let unique: usize = it.next()?.parse().ok()?;
        let instances: usize = it.next()?.parse().ok()?;
        let kind = it.next()?;
        if kind.is_empty() {
            return None;
        }
        report.instances += instances;
        report.unique += unique;
        report.by_kind.insert(kind.to_owned(), (instances, unique));
    }
    Some(report)
}

/// One trace row's identity and the fields a record must agree with.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeadRow {
    pub trace_id: String,
    pub cid: String,
    pub prev: Option<String>,
    pub kind: String,
    pub harness: String,
    pub files: i64,
    pub bytes: i64,
}

/// One line of `trace-archive traces stats --recent`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecentRow {
    pub trace_id: String,
    pub kind: String,
    pub started_at: Option<String>,
    pub ended_at: Option<String>,
    pub updated_at: String,
    pub models: Option<String>,
    pub machine: Option<String>,
    pub files: i64,
    pub bytes: i64,
    pub input_tokens: Option<i64>,
    pub cached_tokens: Option<i64>,
    pub output_tokens: Option<i64>,
}

/// Summary numbers for `trace-archive traces stats` and `validate`.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Stats {
    pub traces: i64,
    pub by_kind: BTreeMap<String, i64>,
    pub file_rows: i64,
    /// Sum of file sizes over all rows (what the traces add up to).
    pub logical_bytes: i64,
    /// Distinct blob CIDs and their total size (what the CAS stores).
    pub distinct_blobs: i64,
    pub stored_bytes: i64,
    pub first_started: Option<String>,
    pub last_started: Option<String>,
    pub last_updated: Option<String>,
    pub input_tokens: i64,
    pub cached_tokens: i64,
    pub cache_write_tokens: i64,
    pub output_tokens: i64,
    pub scrubbed_instances: i64,
    pub machines: Vec<String>,
}

impl Catalog {
    /// Opens a local catalogue (creating parent directories, the schema, and
    /// the local-only tables).
    pub fn open(path: &Path) -> Result<Self> {
        Self::open_with(path, true)
    }

    /// Open the downloaded index in memory, so old source digests cannot
    /// reach a temporary file. Return whether it upgraded from schema 4.
    pub fn index_from_bytes(bytes: Option<&[u8]>) -> Result<(Self, bool)> {
        let mut conn = Connection::open_in_memory().into_diagnostic()?;
        if let Some(bytes) = bytes {
            conn.deserialize_read_exact(MAIN_DB, bytes, bytes.len(), false)
                .into_diagnostic()?;
        }
        conn.pragma_update(None, "temp_store", "MEMORY")
            .into_diagnostic()?;
        let upgraded = Self::version(&conn)? == LEGACY_SCHEMA_VERSION;
        let index = Self::init(conn, false)?;
        if upgraded {
            // Discard free pages that may still hold already-deleted v4 rows.
            index.conn.execute_batch("VACUUM").into_diagnostic()?;
        }
        Ok((index, upgraded))
    }

    /// Copy a local catalogue through SQLite so pending WAL pages are included.
    pub fn index_snapshot(&self) -> Result<Self> {
        let mut conn = Connection::open_in_memory().into_diagnostic()?;
        if !matches!(
            Backup::new(&self.conn, &mut conn)
                .into_diagnostic()?
                .step(-1)
                .into_diagnostic()?,
            StepResult::Done
        ) {
            bail!("catalogue is busy; could not copy it");
        }
        conn.pragma_update(None, "temp_store", "MEMORY")
            .into_diagnostic()?;
        let snapshot = Self::init(conn, false)?;
        // Rebuild the in-memory image in the standalone file format, even if
        // the source's header describes a WAL file.
        snapshot.conn.execute_batch("VACUUM").into_diagnostic()?;
        Ok(snapshot)
    }

    pub fn index_bytes(&self) -> Result<Vec<u8>> {
        Ok(self.conn.serialize(MAIN_DB).into_diagnostic()?.to_vec())
    }

    /// SQLite can split a field across overflow pages. Check logical values
    /// alongside the scan of the complete image, which covers deleted rows.
    pub fn check_scrub_policy(&self, scrubber: &Scrubber) -> Result<()> {
        for table in ["traces", "files"] {
            let mut statement = self
                .conn
                .prepare(&format!("SELECT * FROM {table}"))
                .into_diagnostic()?;
            let columns = statement.column_count();
            let mut rows = statement.query([]).into_diagnostic()?;
            while let Some(row) = rows.next().into_diagnostic()? {
                for column in 0..columns {
                    if let ValueRef::Text(bytes) | ValueRef::Blob(bytes) =
                        row.get_ref(column).into_diagnostic()?
                        && scrubber.scan(bytes).instances > 0
                    {
                        bail!("the index contains restricted metadata");
                    }
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    fn open_index(path: &Path) -> Result<Self> {
        Self::open_with(path, false)
    }

    fn version(conn: &Connection) -> Result<i64> {
        conn.query_row("PRAGMA user_version", [], |row| row.get(0))
            .into_diagnostic()
    }

    fn open_with(path: &Path, local: bool) -> Result<Self> {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent)
                .into_diagnostic()
                .wrap_err_with(|| format!("creating {}", parent.display()))?;
        }
        let conn = Connection::open(path)
            .into_diagnostic()
            .wrap_err_with(|| format!("opening catalogue {}", path.display()))?;
        let restore_wal = if Self::version(&conn)? == LEGACY_SCHEMA_VERSION {
            let mode: String = conn
                .query_row("PRAGMA journal_mode", [], |r| r.get(0))
                .into_diagnostic()?;
            let wal = mode == "wal";
            if wal {
                // Checkpoint and discard historical WAL frames before dropping
                // the digest column. SQLite refuses while readers pin the WAL.
                let mode: String = conn
                    .query_row("PRAGMA journal_mode=DELETE", [], |r| r.get(0))
                    .into_diagnostic()?;
                if mode != "delete" {
                    bail!("could not checkpoint legacy catalogue WAL");
                }
            }
            conn.pragma_update(None, "temp_store", "MEMORY")
                .into_diagnostic()?;
            // Clear old free cells/pages before the secure-delete migration
            // erases the column's live data.
            conn.execute_batch("VACUUM").into_diagnostic()?;
            wal
        } else {
            false
        };
        let catalog = Self::init(conn, local)
            .wrap_err_with(|| format!("initialising catalogue {}", path.display()))?;
        if restore_wal {
            catalog
                .conn
                .pragma_update(None, "journal_mode", "WAL")
                .into_diagnostic()?;
        }
        Ok(catalog)
    }

    fn init(mut conn: Connection, local: bool) -> Result<Self> {
        // Secure delete clears old table and index cells during migration.
        conn.pragma_update(None, "secure_delete", "ON")
            .into_diagnostic()?;
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .into_diagnostic()?;
        let version = Self::version(&tx)?;
        match version {
            0 | SCHEMA_VERSION => {}
            LEGACY_SCHEMA_VERSION => tx
                .execute_batch(
                    "DROP INDEX IF EXISTS files_source_sha256;
                 ALTER TABLE files DROP COLUMN source_sha256;
                 UPDATE files SET source_bytes = NULL, scrub = NULL
                 WHERE trace_id IN (SELECT trace_id FROM traces WHERE harness = 'harbor')
                     AND (path LIKE '%.json' OR path LIKE '%.jsonl');",
                )
                .into_diagnostic()?,
            _ => bail!(
                "catalogue schema version {version} is not supported (this trace-archive uses \
                 {SCHEMA_VERSION}); ingest into a new catalogue"
            ),
        }
        tx.execute_batch(SCHEMA).into_diagnostic()?;
        if local {
            tx.execute_batch(LOCAL_SCHEMA).into_diagnostic()?;
        }
        tx.pragma_update(None, "user_version", SCHEMA_VERSION)
            .into_diagnostic()?;
        tx.commit().into_diagnostic()?;
        Ok(Self { conn })
    }

    /// Opens an existing catalogue read-only (for dry runs and validation:
    /// nothing is created or written). Errors if the file is missing or its
    /// schema is unsupported.
    pub fn open_read_only(path: &Path) -> Result<Self> {
        let conn = Connection::open_with_flags(
            path,
            OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .into_diagnostic()
        .wrap_err_with(|| format!("opening catalogue {} read-only", path.display()))?;
        let version: i64 = conn
            .query_row("PRAGMA user_version", [], |r| r.get(0))
            .into_diagnostic()?;
        if !matches!(version, SCHEMA_VERSION | LEGACY_SCHEMA_VERSION) {
            bail!(
                "catalogue {} has schema version {version}, expected {SCHEMA_VERSION} \
                 (ingest into a new catalogue)",
                path.display()
            );
        }
        Ok(Self { conn })
    }

    /// The `prev` link of a head snapshot: `None` if no trace's head has
    /// this CID, `Some(None)` if it has no `prev`.
    pub fn prev_of(&self, cid: &Cid) -> Result<Option<Option<Cid>>> {
        let row: Option<Option<String>> = self
            .conn
            .query_row(
                "SELECT prev FROM traces WHERE cid = ?1",
                params![cid.to_string()],
                |r| r.get(0),
            )
            .optional()
            .into_diagnostic()?;
        row.map(|prev| prev.as_deref().map(parse_cid).transpose())
            .transpose()
    }

    /// Whether some trace's head is this snapshot.
    #[cfg(test)]
    pub fn has_snapshot(&self, cid: &Cid) -> Result<bool> {
        self.conn
            .query_row(
                "SELECT 1 FROM traces WHERE cid = ?1",
                params![cid.to_string()],
                |_| Ok(()),
            )
            .optional()
            .into_diagnostic()
            .map(|r| r.is_some())
    }

    /// The head snapshot CID of a trace.
    pub fn latest(&self, trace_id: &str) -> Result<Option<Cid>> {
        let text: Option<String> = self
            .conn
            .query_row(
                "SELECT cid FROM traces WHERE trace_id = ?1",
                params![trace_id],
                |r| r.get(0),
            )
            .optional()
            .into_diagnostic()?;
        text.as_deref().map(parse_cid).transpose()
    }

    /// Every trace row (identity and checkable fields), sorted by trace id.
    pub fn head_rows(&self) -> Result<Vec<HeadRow>> {
        let mut stmt = self
            .conn
            .prepare(
                "SELECT trace_id, cid, prev, kind, harness, files, bytes FROM traces \
                 ORDER BY trace_id",
            )
            .into_diagnostic()?;
        let rows = stmt
            .query_map([], |r| {
                Ok(HeadRow {
                    trace_id: r.get(0)?,
                    cid: r.get(1)?,
                    prev: r.get(2)?,
                    kind: r.get(3)?,
                    harness: r.get(4)?,
                    files: r.get(5)?,
                    bytes: r.get(6)?,
                })
            })
            .into_diagnostic()?;
        rows.collect::<rusqlite::Result<_>>().into_diagnostic()
    }

    /// A trace's file rows, sorted by path.
    pub fn file_rows(&self, trace_id: &str) -> Result<Vec<FileRow>> {
        let mut stmt = self
            .conn
            .prepare(
                "SELECT path, cid, bytes, role, mtime FROM files WHERE trace_id = ?1 \
                 ORDER BY path",
            )
            .into_diagnostic()?;
        let rows = stmt
            .query_map(params![trace_id], |r| {
                Ok(FileRow {
                    path: r.get(0)?,
                    cid: r.get(1)?,
                    bytes: r.get(2)?,
                    role: r.get(3)?,
                    mtime: r.get(4)?,
                })
            })
            .into_diagnostic()?;
        rows.collect::<rusqlite::Result<_>>().into_diagnostic()
    }

    /// A trace's catalogued files by path, for skipping unchanged ones.
    pub fn file_cache(
        &self,
        trace_id: &str,
    ) -> Result<std::collections::HashMap<String, CachedFile>> {
        let mut stmt = self
            .conn
            .prepare(
                "SELECT path, cid, bytes, mtime, source_bytes, scrub \
                 FROM files WHERE trace_id = ?1",
            )
            .into_diagnostic()?;
        let rows = stmt
            .query_map(params![trace_id], |r| {
                Ok((
                    r.get::<_, String>(0)?,
                    r.get::<_, String>(1)?,
                    r.get::<_, i64>(2)?,
                    r.get::<_, Option<String>>(3)?,
                    r.get::<_, Option<i64>>(4)?,
                    r.get::<_, Option<String>>(5)?,
                ))
            })
            .into_diagnostic()?;
        let mut out = std::collections::HashMap::new();
        for row in rows {
            let (path, cid, bytes, mtime, source_bytes, scrub) = row.into_diagnostic()?;
            let source = match (source_bytes, scrub) {
                (Some(b), Some(s)) if b >= 0 => Some(FileSource {
                    bytes: b as u64,
                    scrub: s,
                }),
                _ => None,
            };
            out.insert(
                path,
                CachedFile {
                    cid: parse_cid(&cid)?,
                    bytes: u64::try_from(bytes).unwrap_or(0),
                    mtime,
                    source,
                },
            );
        }
        Ok(out)
    }

    /// The `n` most recent traces by `order` (`started_at`, `updated_at` or
    /// `ended_at`; newest first, unknown times last), optionally of one
    /// kind.
    pub fn recent(&self, n: usize, order: &str, kind: Option<&str>) -> Result<Vec<RecentRow>> {
        if !["started_at", "updated_at", "ended_at"].contains(&order) {
            bail!("cannot order by {order:?}");
        }
        let sql = format!(
            "SELECT trace_id, kind, started_at, ended_at, updated_at, models, machine, files, \
             bytes, input_tokens, cached_tokens, output_tokens FROM traces \
             WHERE ?1 IS NULL OR kind = ?1 \
             ORDER BY {order} IS NULL, {order} DESC, trace_id LIMIT ?2"
        );
        let mut stmt = self.conn.prepare(&sql).into_diagnostic()?;
        let rows = stmt
            .query_map(params![kind, i64::try_from(n).unwrap_or(i64::MAX)], |r| {
                Ok(RecentRow {
                    trace_id: r.get(0)?,
                    kind: r.get(1)?,
                    started_at: r.get(2)?,
                    ended_at: r.get(3)?,
                    updated_at: r.get(4)?,
                    models: r.get(5)?,
                    machine: r.get(6)?,
                    files: r.get(7)?,
                    bytes: r.get(8)?,
                    input_tokens: r.get(9)?,
                    cached_tokens: r.get(10)?,
                    output_tokens: r.get(11)?,
                })
            })
            .into_diagnostic()?;
        rows.collect::<rusqlite::Result<_>>().into_diagnostic()
    }

    /// Runs one read-only SQL statement and returns its column names and
    /// rows, each value rendered as text (NULL as empty, blobs as hex).
    pub fn query(&self, sql: &str) -> Result<(Vec<String>, Vec<Vec<String>>)> {
        let mut stmt = self
            .conn
            .prepare(sql)
            .into_diagnostic()
            .wrap_err("preparing the query")?;
        if !stmt.readonly() {
            bail!("only read-only statements are allowed");
        }
        let cols: Vec<String> = stmt
            .column_names()
            .iter()
            .map(|c| (*c).to_owned())
            .collect();
        let n = cols.len();
        let mut rows = stmt.query([]).into_diagnostic()?;
        let mut out = Vec::new();
        while let Some(row) = rows.next().into_diagnostic()? {
            let mut values = Vec::with_capacity(n);
            for i in 0..n {
                use rusqlite::types::ValueRef;
                values.push(match row.get_ref(i).into_diagnostic()? {
                    ValueRef::Null => String::new(),
                    ValueRef::Integer(v) => v.to_string(),
                    ValueRef::Real(v) => v.to_string(),
                    ValueRef::Text(t) => String::from_utf8_lossy(t).into_owned(),
                    ValueRef::Blob(b) => data_encoding::HEXLOWER.encode(b),
                });
            }
            out.push(values);
        }
        Ok((cols, out))
    }

    /// Structural checks of the database itself; returns one message per
    /// problem (empty when valid): SQLite `integrity_check`, the schema
    /// version and tables, CIDs that parse with the right codec (dag-cbor
    /// for heads and `prev`, raw for files), file rows without a trace, and
    /// each trace's `files`/`bytes` matching its file rows.
    pub fn check(&self) -> Result<Vec<String>> {
        let mut problems = Vec::new();
        let integrity: Vec<String> = {
            let mut stmt = self
                .conn
                .prepare("PRAGMA integrity_check")
                .into_diagnostic()?;
            let rows = stmt
                .query_map([], |r| r.get::<_, String>(0))
                .into_diagnostic()?;
            rows.collect::<rusqlite::Result<_>>().into_diagnostic()?
        };
        if integrity != ["ok"] {
            problems.extend(integrity.into_iter().map(|m| format!("integrity: {m}")));
        }
        let version: i64 = self
            .conn
            .query_row("PRAGMA user_version", [], |r| r.get(0))
            .into_diagnostic()?;
        if version != SCHEMA_VERSION {
            problems.push(format!(
                "schema version {version}, expected {SCHEMA_VERSION}"
            ));
            return Ok(problems);
        }
        for row in self.head_rows()? {
            for (what, text, codec) in [
                ("cid", Some(&row.cid), Codec::DagCbor),
                ("prev", row.prev.as_ref(), Codec::DagCbor),
            ] {
                let Some(text) = text else { continue };
                match Cid::parse(text) {
                    Ok(c) if c.codec == codec && c.to_string() == *text => {}
                    Ok(_) => problems.push(format!(
                        "trace {}: {what} {text} is not a canonical dag-cbor CID",
                        row.trace_id
                    )),
                    Err(e) => problems.push(format!(
                        "trace {}: {what} {text:?} does not parse: {e}",
                        row.trace_id
                    )),
                }
            }
        }
        let mut stmt = self
            .conn
            .prepare("SELECT trace_id, path, cid FROM files")
            .into_diagnostic()?;
        let rows = stmt
            .query_map([], |r| {
                Ok((
                    r.get::<_, String>(0)?,
                    r.get::<_, String>(1)?,
                    r.get::<_, String>(2)?,
                ))
            })
            .into_diagnostic()?;
        for row in rows {
            let (trace_id, path, text) = row.into_diagnostic()?;
            match Cid::parse(&text) {
                Ok(c) if c.codec == Codec::Raw && c.to_string() == text => {}
                _ => problems.push(format!(
                    "file {trace_id} {path}: {text:?} is not a canonical raw CID"
                )),
            }
        }
        let orphans: i64 = self
            .conn
            .query_row(
                "SELECT COUNT(*) FROM files f WHERE NOT EXISTS \
                 (SELECT 1 FROM traces t WHERE t.trace_id = f.trace_id)",
                [],
                |r| r.get(0),
            )
            .into_diagnostic()?;
        if orphans > 0 {
            problems.push(format!("{orphans} file rows belong to no trace"));
        }
        let mut stmt = self
            .conn
            .prepare(
                "SELECT t.trace_id, t.files, t.bytes, COUNT(f.path), COALESCE(SUM(f.bytes), 0) \
                 FROM traces t LEFT JOIN files f ON f.trace_id = t.trace_id \
                 GROUP BY t.trace_id HAVING t.files != COUNT(f.path) \
                 OR t.bytes != COALESCE(SUM(f.bytes), 0)",
            )
            .into_diagnostic()?;
        let rows = stmt
            .query_map([], |r| {
                Ok((
                    r.get::<_, String>(0)?,
                    r.get::<_, i64>(1)?,
                    r.get::<_, i64>(2)?,
                    r.get::<_, i64>(3)?,
                    r.get::<_, i64>(4)?,
                ))
            })
            .into_diagnostic()?;
        for row in rows {
            let (id, files, bytes, n, sum) = row.into_diagnostic()?;
            problems.push(format!(
                "trace {id}: says {files} files / {bytes} B, has {n} file rows / {sum} B"
            ));
        }
        Ok(problems)
    }

    pub fn stats(&self) -> Result<Stats> {
        let mut s = Stats::default();
        let c = &self.conn;
        (
            s.traces,
            s.first_started,
            s.last_started,
            s.last_updated,
            s.input_tokens,
            s.cached_tokens,
            s.cache_write_tokens,
            s.output_tokens,
            s.scrubbed_instances,
        ) = c
            .query_row(
                "SELECT COUNT(*), MIN(started_at), MAX(started_at), MAX(updated_at), \
                 COALESCE(SUM(input_tokens), 0), COALESCE(SUM(cached_tokens), 0), \
                 COALESCE(SUM(cache_write_tokens), 0), COALESCE(SUM(output_tokens), 0), \
                 COALESCE(SUM(scrubbed_instances), 0) FROM traces",
                [],
                |r| {
                    Ok((
                        r.get(0)?,
                        r.get(1)?,
                        r.get(2)?,
                        r.get(3)?,
                        r.get(4)?,
                        r.get(5)?,
                        r.get(6)?,
                        r.get(7)?,
                        r.get(8)?,
                    ))
                },
            )
            .into_diagnostic()?;
        (s.file_rows, s.logical_bytes) = c
            .query_row(
                "SELECT COUNT(*), COALESCE(SUM(bytes), 0) FROM files",
                [],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .into_diagnostic()?;
        (s.distinct_blobs, s.stored_bytes) = c
            .query_row(
                "SELECT COUNT(*), COALESCE(SUM(b), 0) FROM \
                 (SELECT cid, MAX(bytes) AS b FROM files GROUP BY cid)",
                [],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .into_diagnostic()?;
        let mut stmt = c
            .prepare("SELECT kind, COUNT(*) FROM traces GROUP BY kind ORDER BY kind")
            .into_diagnostic()?;
        let rows = stmt
            .query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, i64>(1)?)))
            .into_diagnostic()?;
        for row in rows {
            let (k, n) = row.into_diagnostic()?;
            s.by_kind.insert(k, n);
        }
        let mut stmt = c
            .prepare(
                "SELECT DISTINCT machine FROM traces WHERE machine IS NOT NULL ORDER BY machine",
            )
            .into_diagnostic()?;
        let rows = stmt
            .query_map([], |r| r.get::<_, String>(0))
            .into_diagnostic()?;
        s.machines = rows.collect::<rusqlite::Result<_>>().into_diagnostic()?;
        Ok(s)
    }

    /// Moves a trace's head to this snapshot (inserting the trace if new)
    /// and replaces its files, in one transaction.
    #[allow(clippy::too_many_arguments)]
    pub fn record(
        &mut self,
        cid: &Cid,
        trace: &Trace,
        machine: &str,
        author: &str,
        entries: &[Entry],
        sources: &[FileSource],
        scrub: &ScrubTotals,
        prev: Option<&Cid>,
        updated_at: &str,
    ) -> Result<()> {
        let joined = |v: &[String]| (!v.is_empty()).then(|| v.join(","));
        let usage = trace.usage;
        let bytes: u64 = entries.iter().map(|e| e.size).fold(0, u64::saturating_add);
        let tx = self.conn.transaction().into_diagnostic()?;
        tx.execute(
            &format!(
                "INSERT OR REPLACE INTO traces ({TRACE_COLS}) VALUES \
                 (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15, ?16, ?17, \
                 ?18, ?19, ?20, ?21, ?22, ?23, ?24, ?25, ?26, ?27, ?28, ?29, ?30)"
            ),
            params![
                trace.trace_id,
                cid.to_string(),
                prev.map(|p| p.to_string()),
                trace.kind,
                trace.harness,
                trace.session_id,
                trace.parent_session_id,
                trace.task_name,
                trace.trial_name,
                trace.agent,
                joined(&trace.models),
                trace.cwd,
                trace.repo,
                trace.branch,
                (!machine.is_empty()).then_some(machine),
                (!author.is_empty()).then_some(author),
                trace.started_at,
                trace.ended_at,
                usage.map(|u| sql_int(u.input)),
                usage.map(|u| sql_int(u.cache_read)),
                usage.map(|u| sql_int(u.cache_write)),
                usage.map(|u| sql_int(u.output)),
                sql_int(entries.len() as u64),
                sql_int(bytes),
                sql_int(scrub.instances),
                sql_int(scrub.unique),
                joined(&scrub.kinds),
                (!trace.source_path.as_os_str().is_empty())
                    .then(|| trace.source_path.to_string_lossy().into_owned()),
                updated_at,
                meta_json(&trace.meta),
            ],
        )
        .into_diagnostic()?;
        tx.execute(
            "DELETE FROM files WHERE trace_id = ?1",
            params![trace.trace_id],
        )
        .into_diagnostic()?;
        {
            let mut file = tx
                .prepare(&format!(
                    "INSERT OR REPLACE INTO files ({FILE_COLS}) \
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
                ))
                .into_diagnostic()?;
            for (i, e) in entries.iter().enumerate() {
                let source = sources.get(i);
                file.execute(params![
                    trace.trace_id,
                    e.rel,
                    e.blob.to_string(),
                    sql_int(e.size),
                    e.role,
                    e.mtime,
                    source.map(|s| sql_int(s.bytes)),
                    source.map(|s| s.scrub.clone()),
                ])
                .into_diagnostic()?;
            }
        }
        tx.commit()
            .into_diagnostic()
            .wrap_err("committing catalogue record")
    }

    /// Applies this local catalogue's changes to `index` (a copy of the
    /// shared index), touching nothing else. A trace has changed if its head
    /// differs from the one last published (`all` treats every trace as
    /// changed). For each changed trace, by the index's head for it:
    /// - absent: insert it with its files;
    /// - our head: nothing to write (already there);
    /// - our last published head, or our head's `prev`: move it to our head
    ///   and replace its files;
    /// - anything else: someone else moved it; leave it and report a
    ///   conflict.
    pub fn publish_into(
        &self,
        index: &mut Catalog,
        local_path: &Path,
        all: bool,
    ) -> Result<MergeReport> {
        let src = local_path
            .to_str()
            .ok_or_else(|| miette!("non-UTF-8 path {}", local_path.display()))?;
        type Changed = (String, String, Option<String>, Option<String>);
        let changed: Vec<Changed> = {
            let sql = if all {
                "SELECT trace_id, cid, prev, NULL FROM traces ORDER BY trace_id"
            } else {
                "SELECT t.trace_id, t.cid, t.prev, p.cid FROM traces t \
                 LEFT JOIN published p ON p.trace_id = t.trace_id \
                 WHERE p.cid IS NOT t.cid ORDER BY t.trace_id"
            };
            let mut stmt = self.conn.prepare(sql).into_diagnostic()?;
            let rows = stmt
                .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))
                .into_diagnostic()?;
            rows.collect::<rusqlite::Result<_>>().into_diagnostic()?
        };
        let mut report = MergeReport::default();
        if changed.is_empty() {
            return Ok(report);
        }
        index
            .conn
            .execute("ATTACH DATABASE ?1 AS src", params![src])
            .into_diagnostic()
            .wrap_err_with(|| format!("attaching {}", local_path.display()))?;
        let result = (|| -> Result<()> {
            let tx = index.conn.transaction().into_diagnostic()?;
            for (trace_id, ours, prev, published) in &changed {
                let theirs: Option<String> = tx
                    .query_row(
                        "SELECT cid FROM main.traces WHERE trace_id = ?1",
                        params![trace_id],
                        |r| r.get(0),
                    )
                    .optional()
                    .into_diagnostic()?;
                match theirs {
                    Some(t) if &t == ours => report.already += 1,
                    Some(t) if Some(&t) == published.as_ref() || Some(&t) == prev.as_ref() => {
                        copy_trace(&tx, trace_id)?;
                        report.updated += 1;
                    }
                    Some(t) => {
                        report.conflicts.push((trace_id.clone(), t, ours.clone()));
                        continue;
                    }
                    None => {
                        copy_trace(&tx, trace_id)?;
                        report.inserted += 1;
                    }
                }
                report.applied.push((trace_id.clone(), ours.clone()));
            }
            tx.commit().into_diagnostic()
        })();
        index
            .conn
            .execute("DETACH DATABASE src", [])
            .into_diagnostic()?;
        result.map(|()| report)
    }

    /// Replaces a trace's file rows (and its `files`/`bytes` totals) with
    /// `rows`, e.g. rebuilt from its snapshot record. Returns whether
    /// anything changed.
    pub fn replace_files(&mut self, trace_id: &str, rows: &[FileRow]) -> Result<bool> {
        let mut sorted = rows.to_vec();
        sorted.sort_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
        if self.file_rows(trace_id)? == sorted {
            let totals: (i64, i64) = self
                .conn
                .query_row(
                    "SELECT files, bytes FROM traces WHERE trace_id = ?1",
                    params![trace_id],
                    |r| Ok((r.get(0)?, r.get(1)?)),
                )
                .into_diagnostic()?;
            let bytes: i64 = sorted.iter().map(|r| r.bytes).sum();
            if totals == (sorted.len() as i64, bytes) {
                return Ok(false);
            }
        }
        let tx = self.conn.transaction().into_diagnostic()?;
        // Drop rows for paths the record lacks; upsert the rest, keeping the
        // source size and scrub counts where the blob is unchanged.
        tx.execute_batch("CREATE TEMP TABLE IF NOT EXISTS keep_paths (path TEXT PRIMARY KEY); DELETE FROM keep_paths;")
            .into_diagnostic()?;
        {
            let mut keep = tx
                .prepare("INSERT OR IGNORE INTO keep_paths (path) VALUES (?1)")
                .into_diagnostic()?;
            for r in &sorted {
                keep.execute(params![r.path]).into_diagnostic()?;
            }
        }
        tx.execute(
            "DELETE FROM files WHERE trace_id = ?1 AND path NOT IN (SELECT path FROM keep_paths)",
            params![trace_id],
        )
        .into_diagnostic()?;
        {
            let mut stmt = tx
                .prepare(
                    "INSERT INTO files (trace_id, path, cid, bytes, role, mtime) \
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6) \
                     ON CONFLICT(trace_id, path) DO UPDATE SET \
                     source_bytes = CASE WHEN files.cid = excluded.cid THEN files.source_bytes END, \
                     scrub = CASE WHEN files.cid = excluded.cid THEN files.scrub END, \
                     cid = excluded.cid, bytes = excluded.bytes, role = excluded.role, \
                     mtime = excluded.mtime",
                )
                .into_diagnostic()?;
            for r in &sorted {
                stmt.execute(params![trace_id, r.path, r.cid, r.bytes, r.role, r.mtime])
                    .into_diagnostic()?;
            }
        }
        tx.execute_batch("DELETE FROM keep_paths;")
            .into_diagnostic()?;
        let bytes: i64 = sorted.iter().map(|r| r.bytes).sum();
        tx.execute(
            "UPDATE traces SET files = ?2, bytes = ?3 WHERE trace_id = ?1",
            params![trace_id, sorted.len() as i64, bytes],
        )
        .into_diagnostic()?;
        tx.commit().into_diagnostic()?;
        Ok(true)
    }

    /// Saves source sizes and scrub counts for a trace's files, where the
    /// catalogued blob matches (the rows themselves are unchanged).
    pub fn update_sources(
        &mut self,
        trace_id: &str,
        entries: &[Entry],
        sources: &[FileSource],
    ) -> Result<()> {
        let tx = self.conn.transaction().into_diagnostic()?;
        {
            let mut stmt = tx
                .prepare(
                    "UPDATE files SET source_bytes = ?4, scrub = ?5 \
                     WHERE trace_id = ?1 AND path = ?2 AND cid = ?3",
                )
                .into_diagnostic()?;
            for (e, src) in entries.iter().zip(sources) {
                stmt.execute(params![
                    trace_id,
                    e.rel,
                    e.blob.to_string(),
                    sql_int(src.bytes),
                    src.scrub
                ])
                .into_diagnostic()?;
            }
        }
        tx.commit().into_diagnostic()
    }

    /// Trace ids whose `source_path` starts with `prefix`.
    pub fn ids_with_source_prefix(&self, prefix: &str) -> Result<Vec<String>> {
        let mut stmt = self
            .conn
            .prepare("SELECT trace_id FROM traces WHERE substr(source_path, 1, length(?1)) = ?1 ORDER BY trace_id")
            .into_diagnostic()?;
        let rows = stmt
            .query_map(params![prefix], |r| r.get::<_, String>(0))
            .into_diagnostic()?;
        rows.collect::<rusqlite::Result<_>>().into_diagnostic()
    }

    /// Removes traces (their rows, files and, locally, publish state);
    /// returns how many were present. Their records and blobs stay in the CAS
    /// until a GC finds them unreachable.
    pub fn forget(&mut self, trace_ids: &[String]) -> Result<usize> {
        let tx = self.conn.transaction().into_diagnostic()?;
        let has_published: bool = tx
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'published'",
                [],
                |_| Ok(()),
            )
            .optional()
            .into_diagnostic()?
            .is_some();
        let mut n = 0;
        for id in trace_ids {
            n += tx
                .execute("DELETE FROM traces WHERE trace_id = ?1", params![id])
                .into_diagnostic()?;
            tx.execute("DELETE FROM files WHERE trace_id = ?1", params![id])
                .into_diagnostic()?;
            if has_published {
                tx.execute("DELETE FROM published WHERE trace_id = ?1", params![id])
                    .into_diagnostic()?;
            }
        }
        tx.commit().into_diagnostic()?;
        Ok(n)
    }

    /// A trace's `meta` JSON.
    pub fn meta_of(&self, trace_id: &str) -> Result<Option<String>> {
        self.conn
            .query_row(
                "SELECT meta FROM traces WHERE trace_id = ?1",
                params![trace_id],
                |r| r.get(0),
            )
            .optional()
            .into_diagnostic()
            .map(Option::flatten)
    }

    /// Sets a trace's `meta` JSON (e.g. rebuilt from its record); returns
    /// whether it changed.
    pub fn set_meta(&mut self, trace_id: &str, meta: Option<&str>) -> Result<bool> {
        if self.meta_of(trace_id)?.as_deref() == meta {
            return Ok(false);
        }
        self.conn
            .execute(
                "UPDATE traces SET meta = ?2 WHERE trace_id = ?1",
                params![trace_id, meta],
            )
            .into_diagnostic()?;
        Ok(true)
    }

    /// Records heads as published (after the index upload succeeded).
    pub fn mark_published(&mut self, applied: &[(String, String)]) -> Result<()> {
        let tx = self.conn.transaction().into_diagnostic()?;
        {
            let mut stmt = tx
                .prepare("INSERT OR REPLACE INTO published (trace_id, cid) VALUES (?1, ?2)")
                .into_diagnostic()?;
            for (trace_id, cid) in applied {
                stmt.execute(params![trace_id, cid]).into_diagnostic()?;
            }
        }
        tx.commit().into_diagnostic()
    }
}

/// Upserts `src`'s row for `trace_id` into `main`, and replaces its files.
fn copy_trace(tx: &rusqlite::Transaction<'_>, trace_id: &str) -> Result<()> {
    tx.execute(
        &format!(
            "INSERT OR REPLACE INTO main.traces ({TRACE_COLS}) \
             SELECT {TRACE_COLS} FROM src.traces WHERE trace_id = ?1"
        ),
        params![trace_id],
    )
    .into_diagnostic()?;
    tx.execute(
        "DELETE FROM main.files WHERE trace_id = ?1",
        params![trace_id],
    )
    .into_diagnostic()?;
    tx.execute(
        &format!(
            "INSERT INTO main.files ({FILE_COLS}) \
             SELECT {FILE_COLS} FROM src.files WHERE trace_id = ?1"
        ),
        params![trace_id],
    )
    .into_diagnostic()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::traces::snapshot::Usage;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// A fresh directory under the system temp dir, removed on drop.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            static N: AtomicUsize = AtomicUsize::new(0);
            let dir = env::temp_dir().join(format!(
                "sil-catalog-test-{}-{}",
                std::process::id(),
                N.fetch_add(1, Ordering::Relaxed)
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            TempDir(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn cid(byte: u8, codec: Codec) -> Cid {
        Cid {
            codec,
            digest: [byte; 32],
        }
    }

    fn snap(byte: u8) -> Cid {
        cid(byte, Codec::DagCbor)
    }

    fn entry(rel: &str, blob: u8, size: u64) -> Entry {
        Entry {
            rel: rel.to_owned(),
            role: "main",
            mtime: Some("2026-10-01T00:00:00Z".into()),
            blob: cid(blob, Codec::Raw),
            size,
        }
    }

    fn trace(id: &str) -> Trace {
        Trace {
            kind: "claude-session",
            harness: "claude-code",
            trace_id: id.to_owned(),
            session_id: Some(id.to_owned()),
            models: vec!["model-a".into(), "model-b".into()],
            started_at: Some("2026-09-30T00:00:00Z".into()),
            usage: Some(Usage {
                input: 10,
                cache_read: 20,
                cache_write: 30,
                output: 40,
            }),
            source_path: PathBuf::from("/synthetic/session.jsonl"),
            ..Trace::default()
        }
    }

    fn scrub() -> ScrubTotals {
        ScrubTotals {
            instances: 3,
            unique: 2,
            kinds: vec!["claude-oauth".into(), "github-token".into()],
        }
    }

    fn count(cat: &Catalog, table: &str) -> i64 {
        cat.conn
            .query_row(&format!("SELECT COUNT(*) FROM {table}"), [], |r| r.get(0))
            .unwrap()
    }

    fn put(cat: &mut Catalog, id: &str, head: u8, prev: Option<u8>, files: &[Entry]) {
        cat.record(
            &snap(head),
            &trace(id),
            "m",
            "a@example.com",
            files,
            &[],
            &scrub(),
            prev.map(snap).as_ref(),
            "2026-10-02T00:00:00Z",
        )
        .unwrap();
    }

    fn has_table(cat: &Catalog, name: &str) -> bool {
        cat.conn
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?1",
                [name],
                |_| Ok(()),
            )
            .optional()
            .unwrap()
            .is_some()
    }

    #[test]
    fn default_path_shape() {
        let p = default_path().unwrap();
        assert!(p.ends_with("silmaril/traces.sqlite"));
    }

    #[test]
    fn open_is_idempotent_and_index_has_no_local_tables() {
        let tmp = TempDir::new();
        let path = tmp.0.join("a/b/traces.sqlite");
        let cat = Catalog::open(&path).unwrap();
        assert!(has_table(&cat, "published"));
        drop(cat);
        Catalog::open(&path).unwrap();
        let index = Catalog::open_index(&tmp.0.join("index.db")).unwrap();
        assert!(!has_table(&index, "published"));
        assert!(has_table(&index, "traces") && has_table(&index, "files"));
        for name in [
            "traces_cid",
            "traces_started",
            "traces_ended",
            "traces_updated",
            "files_cid",
        ] {
            let n: i64 = index
                .conn
                .query_row(
                    "SELECT COUNT(*) FROM sqlite_master WHERE type = 'index' AND name = ?1",
                    [name],
                    |r| r.get(0),
                )
                .unwrap();
            assert_eq!(n, 1, "{name}");
        }
        assert!(index.check().unwrap().is_empty());
    }

    #[test]
    fn open_rejects_newer_schema() {
        let tmp = TempDir::new();
        let path = tmp.0.join("traces.sqlite");
        let conn = Connection::open(&path).unwrap();
        conn.pragma_update(None, "user_version", SCHEMA_VERSION + 1)
            .unwrap();
        drop(conn);
        assert!(Catalog::open(&path).is_err());
    }

    #[test]
    fn record_moves_the_head_and_replaces_files() {
        let tmp = TempDir::new();
        let mut cat = Catalog::open(&tmp.0.join("db.sqlite")).unwrap();
        put(
            &mut cat,
            "t",
            1,
            None,
            &[entry("a", 1, 10), entry("b", 2, 20)],
        );
        put(
            &mut cat,
            "t",
            1,
            None,
            &[entry("a", 1, 10), entry("b", 2, 20)],
        );
        assert_eq!(count(&cat, "traces"), 1);
        assert_eq!(count(&cat, "files"), 2);
        put(&mut cat, "t", 2, Some(1), &[entry("a", 3, 15)]);
        assert_eq!(cat.latest("t").unwrap(), Some(snap(2)));
        assert_eq!(cat.prev_of(&snap(2)).unwrap(), Some(Some(snap(1))));
        assert_eq!(cat.prev_of(&snap(1)).unwrap(), None);
        assert!(cat.has_snapshot(&snap(2)).unwrap());
        assert!(!cat.has_snapshot(&snap(1)).unwrap());
        let files = cat.file_rows("t").unwrap();
        assert_eq!(
            files,
            vec![FileRow {
                path: "a".into(),
                cid: cid(3, Codec::Raw).to_string(),
                bytes: 15,
                role: Some("main".into()),
                mtime: Some("2026-10-01T00:00:00Z".into()),
            }]
        );
        let heads = cat.head_rows().unwrap();
        assert_eq!(heads.len(), 1);
        assert_eq!(
            (heads[0].files, heads[0].bytes, heads[0].prev.clone()),
            (1, 15, Some(snap(1).to_string()))
        );
        let models: String = cat
            .conn
            .query_row("SELECT models FROM traces", [], |r| r.get(0))
            .unwrap();
        assert_eq!(models, "model-a,model-b");
        assert!(cat.check().unwrap().is_empty());
    }

    #[test]
    fn publish_touches_only_changed_traces() {
        let mut archive = super::super::archive::tests::Fixture::from_env("w6-regression");
        let tmp = TempDir::new();
        let (local_path, index_path) = (tmp.0.join("local.sqlite"), tmp.0.join("index.db"));
        let other_path = tmp.0.join("other.sqlite");
        let mut local = Catalog::open(&local_path).unwrap();
        put(&mut local, "a", 1, None, &[entry("x", 1, 1)]);
        put(&mut local, "b", 2, None, &[entry("y", 2, 2)]);

        // First publish: both new.
        let mut index = Catalog::open_index(&index_path).unwrap();
        let r = local.publish_into(&mut index, &local_path, false).unwrap();
        assert_eq!((r.inserted, r.updated, r.already), (2, 0, 0));
        assert!(r.wrote() && r.conflicts.is_empty());
        local.mark_published(&r.applied).unwrap();
        if let Some(archive) = &mut archive {
            archive.retain(&trace("a"), 1, None, &[entry("x", 1, 1)]);
            archive.retain(&trace("b"), 2, None, &[entry("y", 2, 2)]);
            archive.publish("left", 1, &[("a", 1), ("b", 2)]);
            archive.compact();
        }

        // Another machine adds trace c.
        let mut other = Catalog::open(&other_path).unwrap();
        put(&mut other, "c", 9, None, &[entry("z", 9, 9)]);
        let r = other.publish_into(&mut index, &other_path, false).unwrap();
        assert_eq!(r.inserted, 1);
        other.mark_published(&r.applied).unwrap();
        if let Some(archive) = &mut archive {
            archive.retain(&trace("c"), 9, None, &[entry("z", 9, 9)]);
            archive.publish("right", 1, &[("c", 9)]);
            let root = archive.compact();
            assert_eq!(archive.compact(), root);
        }

        // Nothing changed locally: nothing to do.
        let r = local.publish_into(&mut index, &local_path, false).unwrap();
        assert_eq!(r, MergeReport::default());

        // a moves 1 -> 3: update a only; b and c untouched.
        put(
            &mut local,
            "a",
            3,
            Some(1),
            &[entry("x", 4, 4), entry("w", 5, 5)],
        );
        let r = local.publish_into(&mut index, &local_path, false).unwrap();
        assert_eq!((r.inserted, r.updated, r.already), (0, 1, 0));
        local.mark_published(&r.applied).unwrap();
        assert_eq!(index.latest("a").unwrap(), Some(snap(3)));
        assert_eq!(index.latest("b").unwrap(), Some(snap(2)));
        assert_eq!(index.latest("c").unwrap(), Some(snap(9)));
        assert_eq!(index.file_rows("a").unwrap().len(), 2);
        assert_eq!(count(&index, "files"), 4);
        if let Some(archive) = &mut archive {
            archive.retain(
                &trace("a"),
                3,
                Some(1),
                &[entry("x", 4, 4), entry("w", 5, 5)],
            );
            archive.publish("left", 2, &[("a", 3)]);
            archive.compact();
            archive.expect_heads(&[("a", "left", 3), ("b", "left", 2), ("c", "right", 9)]);
        }
        assert!(index.check().unwrap().is_empty());

        // Someone else moves b to 7 while ours moves 2 -> 8: conflict, the
        // index keeps 7.
        index
            .conn
            .execute(
                "UPDATE traces SET cid = ?1 WHERE trace_id = 'b'",
                [snap(7).to_string()],
            )
            .unwrap();
        put(&mut local, "b", 8, Some(2), &[entry("y", 8, 8)]);
        let r = local.publish_into(&mut index, &local_path, false).unwrap();
        assert_eq!(
            r.conflicts,
            vec![("b".into(), snap(7).to_string(), snap(8).to_string())]
        );
        assert!(!r.wrote() && r.applied.is_empty());
        assert_eq!(index.latest("b").unwrap(), Some(snap(7)));

        // `all` re-checks everything: a is already there, b still conflicts.
        let r = local.publish_into(&mut index, &local_path, true).unwrap();
        assert_eq!((r.already, r.conflicts.len()), (1, 1));
        if let Some(archive) = &mut archive {
            archive.retain(&trace("b"), 7, Some(2), &[entry("y", 7, 7)]);
            archive.retain(&trace("b"), 8, Some(2), &[entry("y", 8, 8)]);
            archive.publish("right", 2, &[("b", 7)]);
            archive.publish("left", 3, &[("b", 8)]);
            let root = archive.compact();
            assert_eq!(archive.compact(), root);
            println!("legacy multi-writer regression checkpoint {root}");
            archive.expect_heads(&[
                ("a", "left", 3),
                ("b", "left", 8),
                ("b", "right", 7),
                ("c", "right", 9),
            ]);
        }
    }

    #[test]
    fn check_finds_inconsistencies_and_stats_add_up() {
        let tmp = TempDir::new();
        let mut cat = Catalog::open(&tmp.0.join("db.sqlite")).unwrap();
        put(
            &mut cat,
            "t",
            1,
            None,
            &[entry("a", 1, 10), entry("b", 1, 10)],
        );
        put(&mut cat, "u", 2, None, &[entry("a", 2, 5)]);
        let s = cat.stats().unwrap();
        assert_eq!((s.traces, s.file_rows, s.logical_bytes), (2, 3, 25));
        assert_eq!((s.distinct_blobs, s.stored_bytes), (2, 15));
        assert_eq!(s.by_kind.get("claude-session"), Some(&2));
        assert_eq!((s.input_tokens, s.output_tokens), (20, 80));
        assert_eq!(s.machines, vec!["m".to_string()]);
        assert!(cat.check().unwrap().is_empty());
        cat.conn
            .execute_batch(
                "INSERT INTO files VALUES ('ghost', 'p', 'not-a-cid', 1, NULL, NULL, NULL, NULL);
                 UPDATE traces SET files = 9 WHERE trace_id = 'u';",
            )
            .unwrap();
        let problems = cat.check().unwrap();
        assert_eq!(problems.len(), 3, "{problems:?}");
    }

    #[test]
    fn replace_files_rewrites_rows_and_totals() {
        let tmp = TempDir::new();
        let mut cat = Catalog::open(&tmp.0.join("db.sqlite")).unwrap();
        put(&mut cat, "t", 1, None, &[entry("a", 1, 10)]);
        let rows = vec![
            FileRow {
                path: "b".into(),
                cid: cid(2, Codec::Raw).to_string(),
                bytes: 4,
                role: None,
                mtime: None,
            },
            FileRow {
                path: "a".into(),
                cid: cid(1, Codec::Raw).to_string(),
                bytes: 10,
                role: Some("main".into()),
                mtime: Some("2026-10-01T00:00:00Z".into()),
            },
        ];
        cat.conn
            .execute(
                "UPDATE files SET source_bytes = 10, scrub = '' \
                 WHERE trace_id = 't' AND path = 'a'",
                [],
            )
            .unwrap();
        assert!(cat.replace_files("t", &rows).unwrap());
        assert!(!cat.replace_files("t", &rows).unwrap());
        // Rows whose blob is unchanged keep their source info.
        let cache = cat.file_cache("t").unwrap();
        assert_eq!(cache["a"].source.as_ref().map(|s| s.bytes), Some(10));
        assert_eq!(cache["b"].source, None);
        assert_eq!(cat.file_rows("t").unwrap()[0].path, "a");
        let h = &cat.head_rows().unwrap()[0];
        assert_eq!((h.files, h.bytes), (2, 14));
        assert!(cat.check().unwrap().is_empty());
    }

    #[test]
    fn recent_orders_and_query_is_read_only() {
        let tmp = TempDir::new();
        let mut cat = Catalog::open(&tmp.0.join("db.sqlite")).unwrap();
        for (id, started) in [
            ("a", Some("2026-09-01T00:00:00Z")),
            ("b", None),
            ("c", Some("2026-10-01T00:00:00Z")),
        ] {
            let mut t = trace(id);
            t.started_at = started.map(str::to_owned);
            cat.record(
                &snap(id.as_bytes()[0]),
                &t,
                "m",
                "",
                &[entry("f", 1, 3)],
                &[],
                &scrub(),
                None,
                "2026-10-02T00:00:00Z",
            )
            .unwrap();
        }
        let ids = |rows: Vec<RecentRow>| rows.into_iter().map(|r| r.trace_id).collect::<Vec<_>>();
        assert_eq!(
            ids(cat.recent(10, "started_at", None).unwrap()),
            ["c", "a", "b"]
        );
        assert_eq!(ids(cat.recent(1, "started_at", None).unwrap()), ["c"]);
        assert!(
            cat.recent(10, "started_at", Some("harbor-run"))
                .unwrap()
                .is_empty()
        );
        assert!(cat.recent(1, "cid; DROP TABLE traces", None).is_err());
        let (cols, rows) = cat
            .query("SELECT trace_id, files, NULL AS n FROM traces ORDER BY trace_id")
            .unwrap();
        assert_eq!(cols, ["trace_id", "files", "n"]);
        assert_eq!(rows[0], ["a", "1", ""]);
        assert!(cat.query("DELETE FROM traces").is_err());
        assert_eq!(count(&cat, "traces"), 3);
    }

    #[test]
    fn forget_removes_rows_and_prefix_selects() {
        let tmp = TempDir::new();
        let mut cat = Catalog::open(&tmp.0.join("db.sqlite")).unwrap();
        put(&mut cat, "a", 1, None, &[entry("x", 1, 1)]);
        put(&mut cat, "b", 2, None, &[entry("y", 2, 2)]);
        cat.mark_published(&[("a".into(), snap(1).to_string())])
            .unwrap();
        // Every fixture trace has source path /synthetic/session.jsonl.
        assert_eq!(
            cat.ids_with_source_prefix("/synthetic/").unwrap(),
            ["a", "b"]
        );
        assert!(cat.ids_with_source_prefix("/elsewhere").unwrap().is_empty());
        assert_eq!(cat.forget(&["a".into(), "missing".into()]).unwrap(), 1);
        assert_eq!(cat.latest("a").unwrap(), None);
        assert_eq!(count(&cat, "files"), 1);
        assert_eq!(count(&cat, "published"), 0);
        assert!(cat.check().unwrap().is_empty());
        let mut index = Catalog::open_index(&tmp.0.join("index.db")).unwrap();
        assert_eq!(index.forget(&["b".into()]).unwrap(), 0);
    }

    #[test]
    fn scrub_counts_round_trip() {
        let mut r = crate::cas::scrub::Report::default();
        assert_eq!(format_scrub(&r), "");
        assert_eq!(parse_scrub(""), Some(r.clone()));
        r.by_kind.insert("claude-oauth".into(), (5, 1));
        r.by_kind.insert("r2-secret".into(), (3, 2));
        r.instances = 8;
        r.unique = 3;
        let text = format_scrub(&r);
        assert_eq!(text, "claude-oauth:5:1,r2-secret:3:2");
        assert_eq!(parse_scrub(&text), Some(r));
        for bad in ["x", "x:1", ":1:1", "x:a:1", "x:1:1,"] {
            assert_eq!(parse_scrub(bad), None, "{bad}");
        }
    }

    #[test]
    fn read_only_requires_current_schema() {
        let tmp = TempDir::new();
        let path = tmp.0.join("db.sqlite");
        assert!(Catalog::open_read_only(&path).is_err());
        Catalog::open(&path).unwrap();
        let ro = Catalog::open_read_only(&path).unwrap();
        assert_eq!(ro.latest("missing").unwrap(), None);
    }

    #[test]
    fn index_snapshot_includes_local_wal() {
        let tmp = TempDir::new();
        let path = tmp.0.join("db.sqlite");
        let mut cat = Catalog::open(&path).unwrap();
        cat.conn.pragma_update(None, "journal_mode", "WAL").unwrap();
        put(&mut cat, "t", 1, None, &[entry("a", 1, 10)]);

        let copy = Catalog::open_read_only(&path)
            .unwrap()
            .index_snapshot()
            .unwrap();
        assert_eq!(count(&copy, "files"), 1);
        let (reopened, _) = Catalog::index_from_bytes(Some(&copy.index_bytes().unwrap())).unwrap();
        assert_eq!(count(&reopened, "files"), 1);
    }

    #[test]
    fn legacy_source_digest_is_erased_from_local_and_shared_images() {
        let tmp = TempDir::new();
        let path = tmp.0.join("db.sqlite");
        let mut cat = Catalog::open(&path).unwrap();
        put(&mut cat, "t", 1, None, &[entry("a", 1, 10)]);
        let digest = "c4477fff07fdb8cfea234d2ef87f4e116904c316143b24d285ac9e4fdccfc4207";
        cat.conn
            .execute_batch(
                "PRAGMA user_version = 4;
             ALTER TABLE files ADD COLUMN source_sha256 TEXT;
             CREATE INDEX files_source_sha256 ON files(source_sha256);",
            )
            .unwrap();
        cat.conn
            .execute("UPDATE files SET source_sha256 = ?", [digest])
            .unwrap();
        let deleted_digest = "c8e68dbe355843a18586761fe419d1a834d58cac086e289718f78e0a98ec6c184";
        put(&mut cat, "deleted", 2, None, &[entry("b", 1, 10)]);
        cat.conn
            .pragma_update(None, "secure_delete", "OFF")
            .unwrap();
        cat.conn
            .execute(
                "UPDATE files SET source_sha256 = ? WHERE trace_id = 'deleted'",
                [deleted_digest],
            )
            .unwrap();
        cat.conn
            .execute("DELETE FROM files WHERE trace_id = 'deleted'", [])
            .unwrap();
        cat.conn
            .execute("DELETE FROM traces WHERE trace_id = 'deleted'", [])
            .unwrap();
        drop(cat);

        let contains = |bytes: &[u8], digest: &str| {
            bytes
                .windows(digest.len())
                .any(|window| window == digest.as_bytes())
        };
        let has_digest = |bytes: &[u8]| contains(bytes, digest) || contains(bytes, deleted_digest);
        let old = fs::read(&path).unwrap();
        assert!(contains(&old, digest));
        assert!(contains(&old, deleted_digest));
        let (remote, upgraded) = Catalog::index_from_bytes(Some(&old)).unwrap();
        assert!(upgraded);
        assert!(!has_digest(&remote.index_bytes().unwrap()));
        assert_eq!(count(&remote, "files"), 1);
        assert!(remote.check().unwrap().is_empty());
        assert_eq!(fs::read(&path).unwrap(), old);

        let cat = Catalog::open(&path).unwrap();
        assert_eq!(count(&cat, "files"), 1);
        drop(cat);
        assert!(!has_digest(&fs::read(&path).unwrap()));
    }
}

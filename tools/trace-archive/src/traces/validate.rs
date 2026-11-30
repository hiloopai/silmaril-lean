//! `trace-archive traces validate`: checks the shared index and the BDASL snapshot
//! records it points to.
//!
//! 1. The index itself: SQLite integrity, schema version, canonical CIDs of
//!    the right codecs, no orphan file rows, per-trace file counts and sizes
//!    ([`Catalog::check`]). Then index statistics.
//! 2. Each head record (all, or a seeded random `--sample N`): fetched and
//!    re-hashed against its CID; strictly decoded as canonical DAG-CBOR
//!    (which implies re-encoding gives the same bytes); checked against the
//!    `vc.cov.traces.snapshot` lexicon ([`check_record`]); and compared with
//!    its index rows ([`compare`]).
//! 3. What those records link to: `prev` and every file blob must exist
//!    (HEAD); with `--deep`, blobs are downloaded and re-hashed, and sizes
//!    checked.
//!
//! Lexicon `knownValues` are open sets, so unknown kinds, harnesses and
//! roles, and unknown fields, are warnings rather than errors.

use super::catalog::{FileRow, HeadRow, Stats};
use super::snapshot::{SCRUBBER, TYPE, is_datetime};
use crate::cas::cid::{Cid, Codec};
use crate::cas::dagcbor::{self, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const KINDS: &[&str] = &[
    "claude-session",
    "codex-session",
    "harbor-experiment",
    "harbor-trial",
    "harbor-job",
    "harbor-run",
];
pub const HARNESSES: &[&str] = &["claude-code", "codex", "harbor"];
pub const ROLES: &[&str] = &[
    "main",
    "subagent",
    "workflow-agent",
    "workflow-journal",
    "workflow-run",
    "meta",
    "tool-result",
    "script",
    "trajectory",
    "result",
    "config",
    "log",
    "verifier",
    "artifact",
    "other",
];

const RECORD_FIELDS: &[&str] = &[
    "$type",
    "kind",
    "harness",
    "sessionId",
    "parentSessionId",
    "taskName",
    "trialName",
    "agent",
    "models",
    "machine",
    "author",
    "cwd",
    "repo",
    "branch",
    "startedAt",
    "endedAt",
    "usage",
    "scrub",
    "files",
    "prev",
    "createdAt",
    "harbor",
    "claude",
    "codex",
];

/// Field types of the harness objects (`vc.cov.traces.defs#harbor`,
/// `#claude`, `#codex`): text, non-negative integer, boolean, decimal text,
/// or the manifest check object.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldType {
    Text,
    Int,
    Bool,
    Decimal,
    Manifest,
}

fn harness_fields(key: &str) -> &'static [(&'static str, FieldType)] {
    use FieldType::*;
    match key {
        "harbor" => &[
            ("experiment", Text),
            ("date", Text),
            ("run", Text),
            ("job", Text),
            ("label", Text),
            ("taskSha256", Text),
            ("taskChecksum", Text),
            ("provider", Text),
            ("effort", Text),
            ("guided", Bool),
            ("repetition", Int),
            ("reward", Decimal),
            ("success", Bool),
            ("criterionMet", Bool),
            ("trialStatus", Text),
            ("workerState", Text),
            ("exception", Bool),
            ("estimatedCostUsd", Decimal),
            ("actualCostUsd", Decimal),
            ("sourceCommit", Text),
            ("sourceDirty", Bool),
            ("box", Text),
            ("concurrency", Int),
            ("runs", Int),
            ("agentTimeoutSeconds", Int),
            ("agentVersion", Text),
            ("harborVersion", Text),
            ("codexVersion", Text),
            ("runtimeImage", Text),
            ("traceManifestMatches", Bool),
            ("manifest", Manifest),
        ],
        "claude" => &[
            ("cliVersion", Text),
            ("entrypoint", Text),
            ("subagents", Int),
            ("workflowAgents", Int),
            ("workflows", Int),
        ],
        "codex" => &[
            ("cliVersion", Text),
            ("originator", Text),
            ("modelProvider", Text),
            ("source", Text),
        ],
        _ => &[],
    }
}

/// Checks a harness object's fields against [`harness_fields`].
fn check_harness(f: &mut Findings, key: &str, v: &Value) {
    let Value::Map(m) = v else {
        f.err(format!("{key} is not a map"));
        return;
    };
    let fields = harness_fields(key);
    for (name, value) in m {
        let Some((_, ty)) = fields.iter().find(|(n, _)| n == name) else {
            f.warn(format!("unknown {key} field {name:?}"));
            continue;
        };
        let ok = match (ty, value) {
            (FieldType::Text, Value::Text(_)) | (FieldType::Bool, Value::Bool(_)) => true,
            (FieldType::Int, Value::Int(n)) => *n >= 0,
            (FieldType::Decimal, Value::Text(t)) => t.parse::<f64>().is_ok_and(f64::is_finite),
            (FieldType::Manifest, Value::Map(mc)) => ["files", "verified", "mismatched", "missing"]
                .iter()
                .all(|k| matches!(mc.get(*k), Some(Value::Int(n)) if *n >= 0)),
            _ => false,
        };
        if !ok {
            f.err(format!("{key}.{name} has the wrong type"));
        }
    }
}

/// Problems (`errors`) and forward-compatible oddities (`warnings`).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Findings {
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
}

impl Findings {
    fn err(&mut self, msg: impl Into<String>) {
        self.errors.push(msg.into());
    }
    fn warn(&mut self, msg: impl Into<String>) {
        self.warnings.push(msg.into());
    }
}

fn text<'a>(
    f: &mut Findings,
    map: &'a BTreeMap<String, Value>,
    key: &str,
    required: bool,
) -> Option<&'a str> {
    match map.get(key) {
        Some(Value::Text(s)) => Some(s),
        Some(_) => {
            f.err(format!("{key} is not a string"));
            None
        }
        None => {
            if required {
                f.err(format!("{key} is missing"));
            }
            None
        }
    }
}

fn nonneg(
    f: &mut Findings,
    map: &BTreeMap<String, Value>,
    key: &str,
    required: bool,
) -> Option<i64> {
    match map.get(key) {
        Some(Value::Int(n)) if *n >= 0 => Some(*n),
        Some(Value::Int(_)) => {
            f.err(format!("{key} is negative"));
            None
        }
        Some(_) => {
            f.err(format!("{key} is not an integer"));
            None
        }
        None => {
            if required {
                f.err(format!("{key} is missing"));
            }
            None
        }
    }
}

fn datetime(f: &mut Findings, map: &BTreeMap<String, Value>, key: &str, required: bool) {
    if let Some(s) = text(f, map, key, required)
        && !is_datetime(s)
    {
        f.err(format!("{key} {s:?} is not an RFC 3339 datetime"));
    }
}

fn known(f: &mut Findings, what: &str, value: &str, set: &[&str]) {
    if !set.contains(&value) {
        f.warn(format!("unknown {what} {value:?}"));
    }
}

fn link(f: &mut Findings, what: &str, v: &Value, codec: Codec) -> Option<Cid> {
    match v {
        Value::Link(c) if c.codec == codec => Some(*c),
        Value::Link(c) => {
            f.err(format!("{what} {c} has the wrong codec"));
            None
        }
        _ => {
            f.err(format!("{what} is not a link"));
            None
        }
    }
}

/// A snapshot path: relative, '/'-separated, no empty, `.` or `..` segments.
fn valid_path(p: &str) -> bool {
    !p.is_empty()
        && p.split('/')
            .all(|seg| !seg.is_empty() && seg != "." && seg != "..")
}

/// Checks a decoded record against the `vc.cov.traces.snapshot` lexicon.
pub fn check_record(v: &Value) -> Findings {
    let mut f = Findings::default();
    let Value::Map(map) = v else {
        f.err("record is not a map");
        return f;
    };
    match text(&mut f, map, "$type", true) {
        Some(t) if t != TYPE => f.err(format!("$type is {t:?}, expected {TYPE:?}")),
        _ => {}
    }
    if let Some(k) = text(&mut f, map, "kind", true) {
        known(&mut f, "kind", k, KINDS);
    }
    if let Some(h) = text(&mut f, map, "harness", true) {
        known(&mut f, "harness", h, HARNESSES);
    }
    for key in [
        "sessionId",
        "parentSessionId",
        "taskName",
        "trialName",
        "agent",
        "machine",
        "author",
        "cwd",
        "repo",
        "branch",
    ] {
        text(&mut f, map, key, false);
    }
    datetime(&mut f, map, "startedAt", false);
    datetime(&mut f, map, "endedAt", false);
    datetime(&mut f, map, "createdAt", true);
    match map.get("models") {
        None => {}
        Some(Value::Array(items)) if items.iter().all(|m| matches!(m, Value::Text(_))) => {}
        Some(_) => f.err("models is not an array of strings"),
    }
    match map.get("usage") {
        None => {}
        Some(Value::Map(u)) => {
            for key in ["input", "cacheRead", "cacheWrite", "output"] {
                nonneg(&mut f, u, key, false);
            }
            for key in u.keys() {
                if !["input", "cacheRead", "cacheWrite", "output"].contains(&key.as_str()) {
                    f.warn(format!("unknown usage field {key:?}"));
                }
            }
        }
        Some(_) => f.err("usage is not a map"),
    }
    match map.get("scrub") {
        None => {}
        Some(Value::Map(s)) => {
            if let Some(name) = text(&mut f, s, "scrubber", true)
                && name != SCRUBBER
            {
                f.warn(format!(
                    "scrubber {name:?} (this trace-archive writes {SCRUBBER:?})"
                ));
            }
            nonneg(&mut f, s, "instances", true);
            nonneg(&mut f, s, "unique", true);
            match s.get("kinds") {
                None => {}
                Some(Value::Array(items)) if items.iter().all(|k| matches!(k, Value::Text(_))) => {}
                Some(_) => f.err("scrub.kinds is not an array of strings"),
            }
        }
        Some(_) => f.err("scrub is not a map"),
    }
    if let Some(prev) = map.get("prev") {
        link(&mut f, "prev", prev, Codec::DagCbor);
    }
    for key in ["harbor", "claude", "codex"] {
        if let Some(v) = map.get(key) {
            check_harness(&mut f, key, v);
        }
    }
    match map.get("files") {
        None => f.err("files is missing"),
        Some(Value::Array(items)) => {
            let mut last: Option<&str> = None;
            for (i, item) in items.iter().enumerate() {
                let Value::Map(e) = item else {
                    f.err(format!("files[{i}] is not a map"));
                    continue;
                };
                let mut ef = Findings::default();
                let path = text(&mut ef, e, "path", true);
                if let Some(p) = path {
                    if !valid_path(p) {
                        ef.err(format!("path {p:?} is not a clean relative path"));
                    }
                    if let Some(prev) = last
                        && prev.as_bytes() >= p.as_bytes()
                    {
                        ef.err(format!("not sorted after {prev:?} (or duplicate)"));
                    }
                    last = Some(p);
                }
                match e.get("blob") {
                    Some(b) => {
                        link(&mut ef, "blob", b, Codec::Raw);
                    }
                    None => ef.err("blob is missing"),
                }
                nonneg(&mut ef, e, "size", true);
                datetime(&mut ef, e, "mtime", false);
                if let Some(r) = text(&mut ef, e, "role", false) {
                    known(&mut ef, "role", r, ROLES);
                }
                for key in e.keys() {
                    if !["path", "blob", "size", "mtime", "role"].contains(&key.as_str()) {
                        ef.warn(format!("unknown field {key:?}"));
                    }
                }
                let label = path.map_or_else(|| format!("files[{i}]"), |p| format!("file {p:?}"));
                f.errors
                    .extend(ef.errors.into_iter().map(|m| format!("{label}: {m}")));
                f.warnings
                    .extend(ef.warnings.into_iter().map(|m| format!("{label}: {m}")));
            }
        }
        Some(_) => f.err("files is not an array"),
    }
    for key in map.keys() {
        if !RECORD_FIELDS.contains(&key.as_str()) {
            f.warn(format!("unknown field {key:?}"));
        }
    }
    f
}

/// Compares a record with its index rows.
pub fn compare(v: &Value, head: &HeadRow, rows: &[FileRow]) -> Vec<String> {
    let mut out = Vec::new();
    let Value::Map(map) = v else {
        return out;
    };
    let get_text = |k: &str| match map.get(k) {
        Some(Value::Text(s)) => Some(s.as_str()),
        _ => None,
    };
    if get_text("kind") != Some(head.kind.as_str()) {
        out.push(format!(
            "index kind {:?} differs from the record",
            head.kind
        ));
    }
    if get_text("harness") != Some(head.harness.as_str()) {
        out.push(format!(
            "index harness {:?} differs from the record",
            head.harness
        ));
    }
    let prev = match map.get("prev") {
        Some(Value::Link(c)) => Some(c.to_string()),
        _ => None,
    };
    if prev != head.prev {
        out.push(format!(
            "index prev {:?} differs from the record's {:?}",
            head.prev, prev
        ));
    }
    let record = record_files(v);
    if head.files != record.len() as i64 {
        out.push(format!(
            "index says {} files, the record has {}",
            head.files,
            record.len()
        ));
    }
    let bytes: i64 = record.iter().map(|r| r.bytes).sum();
    if head.bytes != bytes {
        out.push(format!(
            "index says {} B, the record's files add up to {bytes} B",
            head.bytes
        ));
    }
    if rows != record.as_slice() {
        let by_path = |v: &[FileRow]| -> BTreeMap<String, FileRow> {
            v.iter().map(|r| (r.path.clone(), r.clone())).collect()
        };
        let (a, b) = (by_path(rows), by_path(&record));
        let paths: BTreeSet<&String> = a.keys().chain(b.keys()).collect();
        let diffs: Vec<String> = paths
            .into_iter()
            .filter(|p| a.get(*p) != b.get(*p))
            .take(5)
            .map(|p| match (a.get(p), b.get(p)) {
                (Some(_), None) => format!("{p:?} only in the index"),
                (None, Some(_)) => format!("{p:?} only in the record"),
                _ => format!("{p:?} differs"),
            })
            .collect();
        out.push(format!(
            "file rows differ from the record: {}",
            diffs.join(", ")
        ));
    }
    out
}

/// A record's `files` as index rows, in record order; malformed entries
/// (which [`check_record`] reports) are skipped.
pub fn record_files(v: &Value) -> Vec<FileRow> {
    let Value::Map(map) = v else {
        return Vec::new();
    };
    let Some(Value::Array(files)) = map.get("files") else {
        return Vec::new();
    };
    files
        .iter()
        .filter_map(|e| {
            let Value::Map(e) = e else { return None };
            let t = |k: &str| match e.get(k) {
                Some(Value::Text(s)) => Some(s.clone()),
                _ => None,
            };
            Some(FileRow {
                path: t("path")?,
                cid: match e.get("blob") {
                    Some(Value::Link(c)) => c.to_string(),
                    _ => return None,
                },
                bytes: match e.get("size") {
                    Some(Value::Int(n)) => *n,
                    _ => return None,
                },
                role: t("role"),
                mtime: t("mtime"),
            })
        })
        .collect()
}

/// The record's harness object (`harbor`, `claude` or `codex`) as the
/// index stores it ([`super::catalog::meta_json`]).
pub fn record_meta(v: &Value) -> Option<String> {
    let Value::Map(map) = v else { return None };
    ["harbor", "claude", "codex"]
        .iter()
        .find_map(|k| match map.get(*k) {
            Some(Value::Map(m)) => super::catalog::meta_json(m),
            _ => None,
        })
}

/// Fetched-object checks: the bytes hash to `cid`, and decode strictly.
pub fn decode_record(cid: &Cid, bytes: &[u8]) -> Result<Value, String> {
    if cid.codec != Codec::DagCbor {
        return Err(format!("{cid} is not a dag-cbor CID"));
    }
    if Cid::with_codec(Codec::DagCbor, bytes) != *cid {
        return Err("bytes do not hash to the CID".into());
    }
    let value = dagcbor::decode(bytes).map_err(|e| format!("not canonical DAG-CBOR: {e}"))?;
    if dagcbor::encode(&value) != bytes {
        return Err("re-encoding does not reproduce the bytes".into());
    }
    Ok(value)
}

/// The raw blob CIDs a record links to, and its `prev`.
pub fn links(v: &Value) -> (Vec<(Cid, i64)>, Option<Cid>) {
    let Value::Map(map) = v else {
        return (Vec::new(), None);
    };
    let prev = match map.get("prev") {
        Some(Value::Link(c)) => Some(*c),
        _ => None,
    };
    let blobs = match map.get("files") {
        Some(Value::Array(files)) => files
            .iter()
            .filter_map(|e| match e {
                Value::Map(e) => match (e.get("blob"), e.get("size")) {
                    (Some(Value::Link(c)), Some(Value::Int(n))) => Some((*c, *n)),
                    _ => None,
                },
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    };
    (blobs, prev)
}

/// SplitMix64: a tiny deterministic PRNG for reproducible samples.
pub struct SplitMix64(u64);

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform in `0..n` (n > 0), by rejection to avoid modulo bias.
    pub fn below(&mut self, n: u64) -> u64 {
        let zone = u64::MAX - u64::MAX % n;
        loop {
            let x = self.next_u64();
            if x < zone {
                return x % n;
            }
        }
    }
}

/// `n` items chosen uniformly without replacement (partial Fisher–Yates),
/// returned in their original order. All of them when `n >= len`.
pub fn sample<T: Clone>(items: &[T], n: usize, seed: u64) -> Vec<T> {
    if n >= items.len() {
        return items.to_vec();
    }
    let mut idx: Vec<usize> = (0..items.len()).collect();
    let mut rng = SplitMix64::new(seed);
    for i in 0..n {
        let j = i + rng.below((idx.len() - i) as u64) as usize;
        idx.swap(i, j);
    }
    let mut chosen = idx[..n].to_vec();
    chosen.sort_unstable();
    chosen.into_iter().map(|i| items[i].clone()).collect()
}

/// `# …` lines describing the index.
pub fn stats_lines(s: &Stats) -> Vec<String> {
    let kinds: Vec<String> = s.by_kind.iter().map(|(k, n)| format!("{k}:{n}")).collect();
    let saved = if s.logical_bytes > 0 {
        100.0 * (1.0 - s.stored_bytes as f64 / s.logical_bytes as f64)
    } else {
        0.0
    };
    let size = |b: i64| crate::cas::human_size(u64::try_from(b).unwrap_or(0));
    vec![
        format!("traces: {} [{}]", s.traces, kinds.join(", ")),
        format!(
            "files: {} rows ({}), {} distinct blobs ({}, {saved:.0}% saved by dedup)",
            s.file_rows,
            size(s.logical_bytes),
            s.distinct_blobs,
            size(s.stored_bytes)
        ),
        format!(
            "started: {} .. {}; last updated: {}",
            s.first_started.as_deref().unwrap_or("-"),
            s.last_started.as_deref().unwrap_or("-"),
            s.last_updated.as_deref().unwrap_or("-")
        ),
        format!(
            "tokens: input {}, cache read {}, cache write {}, output {}",
            s.input_tokens, s.cached_tokens, s.cache_write_tokens, s.output_tokens
        ),
        format!(
            "scrubbed instances: {}; machines: {}",
            s.scrubbed_instances,
            if s.machines.is_empty() {
                "-".to_owned()
            } else {
                s.machines.join(", ")
            }
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::traces::snapshot::{self, Entry, ScrubTotals, Trace};

    fn cid(byte: u8, codec: Codec) -> Cid {
        Cid {
            codec,
            digest: [byte; 32],
        }
    }

    fn good() -> Value {
        let trace = Trace {
            kind: "harbor-trial",
            harness: "harbor",
            trace_id: "harbor:j/t".into(),
            started_at: Some("2026-10-01T00:00:00Z".into()),
            models: vec!["m".into()],
            ..Trace::default()
        };
        let entries = [
            Entry {
                rel: "result.json".into(),
                role: "result",
                mtime: Some("2026-10-01T00:00:00Z".into()),
                blob: cid(1, Codec::Raw),
                size: 3,
            },
            Entry {
                rel: "agent/trajectory.json".into(),
                role: "trajectory",
                mtime: None,
                blob: cid(2, Codec::Raw),
                size: 4,
            },
        ];
        snapshot::record(
            &trace,
            "box",
            "a@example.com",
            &entries,
            &ScrubTotals::default(),
            Some(cid(9, Codec::DagCbor)),
            "2026-10-02T00:00:00Z",
        )
    }

    fn map_mut(v: &mut Value) -> &mut BTreeMap<String, Value> {
        match v {
            Value::Map(m) => m,
            _ => unreachable!(),
        }
    }

    #[test]
    fn a_built_record_is_valid_and_round_trips() {
        let v = good();
        let f = check_record(&v);
        assert!(f.errors.is_empty() && f.warnings.is_empty(), "{f:?}");
        let (c, bytes) = dagcbor::encode_with_cid(&v);
        assert_eq!(decode_record(&c, &bytes).unwrap(), v);
        let mut tampered = bytes.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert!(decode_record(&c, &tampered).is_err());
        assert!(decode_record(&cid(1, Codec::Raw), &bytes).is_err());
        let (blobs, prev) = links(&v);
        assert_eq!(blobs.len(), 2);
        assert_eq!(prev, Some(cid(9, Codec::DagCbor)));
    }

    #[test]
    fn lexicon_violations_are_errors_and_unknowns_warnings() {
        let mut v = good();
        let m = map_mut(&mut v);
        m.insert("$type".into(), Value::Text("x.y".into()));
        m.insert("createdAt".into(), Value::Text("yesterday".into()));
        m.insert("prev".into(), Value::Link(cid(3, Codec::Raw)));
        m.insert("kind".into(), Value::Text("new-kind".into()));
        m.insert("extra".into(), Value::Null);
        if let Some(Value::Array(files)) = m.get_mut("files") {
            files.swap(0, 1);
            if let Value::Map(e) = &mut files[0] {
                e.insert("size".into(), Value::Int(-1));
                e.insert("path".into(), Value::Text("zz/./x".into()));
            }
        }
        let f = check_record(&v);
        assert_eq!(f.errors.len(), 6, "{:?}", f.errors);
        assert_eq!(f.warnings.len(), 2, "{:?}", f.warnings);
        m_missing_files();
    }

    fn m_missing_files() {
        let mut v = good();
        map_mut(&mut v).remove("files");
        assert!(
            check_record(&v)
                .errors
                .contains(&"files is missing".to_string())
        );
        assert!(!check_record(&Value::Int(1)).errors.is_empty());
    }

    #[test]
    fn compare_spots_index_drift() {
        let v = good();
        let rows = vec![
            FileRow {
                path: "agent/trajectory.json".into(),
                cid: cid(2, Codec::Raw).to_string(),
                bytes: 4,
                role: Some("trajectory".into()),
                mtime: None,
            },
            FileRow {
                path: "result.json".into(),
                cid: cid(1, Codec::Raw).to_string(),
                bytes: 3,
                role: Some("result".into()),
                mtime: Some("2026-10-01T00:00:00Z".into()),
            },
        ];
        let head = HeadRow {
            trace_id: "harbor:j/t".into(),
            cid: String::new(),
            prev: Some(cid(9, Codec::DagCbor).to_string()),
            kind: "harbor-trial".into(),
            harness: "harbor".into(),
            files: 2,
            bytes: 7,
        };
        assert!(compare(&v, &head, &rows).is_empty());
        let mut bad = head.clone();
        bad.prev = None;
        bad.bytes = 8;
        assert_eq!(compare(&v, &bad, &rows).len(), 2);
        let mut fewer = rows.clone();
        fewer.pop();
        let diff = compare(&v, &head, &fewer);
        assert_eq!(diff.len(), 1);
        assert!(
            diff[0].contains("\"result.json\" only in the record"),
            "{diff:?}"
        );
    }

    #[test]
    fn samples_are_deterministic_uniform_subsets() {
        let items: Vec<u32> = (0..100).collect();
        let a = sample(&items, 10, 42);
        assert_eq!(a, sample(&items, 10, 42));
        assert_ne!(a, sample(&items, 10, 43));
        assert_eq!(a.len(), 10);
        assert!(a.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(sample(&items, 1000, 1), items);
        // Every item gets picked eventually.
        let mut seen = BTreeSet::new();
        for seed in 0..200 {
            seen.extend(sample(&items, 5, seed));
        }
        assert_eq!(seen.len(), 100);
    }

    #[test]
    fn paths_must_be_clean() {
        assert!(valid_path("a/b.json"));
        for p in ["", "/a", "a//b", "./a", "a/..", "a/"] {
            assert!(!valid_path(p), "{p}");
        }
    }
}

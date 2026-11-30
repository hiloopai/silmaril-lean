//! Building `vc.cov.traces.snapshot` records (see the lexicon in
//! `lexicons/vc/cov/traces/`).

use crate::cas::cid::Cid;
use crate::cas::dagcbor::Value;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

pub const TYPE: &str = "vc.cov.traces.snapshot";
pub const SCRUBBER: &str = "sil-scrub/1";

/// One file found for a trace.
#[derive(Debug, Clone)]
pub struct SourceFile {
    /// Absolute path on disk.
    pub abs: PathBuf,
    /// Path relative to the snapshot root, '/'-separated.
    pub rel: String,
    /// One of the lexicon's `entry.role` known values.
    pub role: &'static str,
    /// RFC 3339 UTC, seconds precision.
    pub mtime: Option<String>,
}

/// A discovered trace and its metadata (as much as is cheap to extract).
#[derive(Debug, Clone, Default)]
pub struct Trace {
    pub kind: &'static str,
    pub harness: &'static str,
    /// Stable identifier for "the same trace" across snapshots: session id,
    /// or `harbor:<job>/<trial>`.
    pub trace_id: String,
    pub session_id: Option<String>,
    pub parent_session_id: Option<String>,
    pub task_name: Option<String>,
    pub trial_name: Option<String>,
    pub agent: Option<String>,
    pub models: Vec<String>,
    pub cwd: Option<String>,
    pub repo: Option<String>,
    pub branch: Option<String>,
    pub started_at: Option<String>,
    pub ended_at: Option<String>,
    pub usage: Option<Usage>,
    pub files: Vec<SourceFile>,
    /// The path that names this trace in the catalogue (the main file or dir).
    pub source_path: PathBuf,
    /// Harness-specific metadata, recorded under [`meta_key`] (`harbor`,
    /// `claude` or `codex`); omitted when empty. Decimals (rewards, costs)
    /// are text, since records have no floats.
    pub meta: BTreeMap<String, Value>,
    /// The harness's own manifest of this trace's files, when it has one
    /// (Harbor's `trace-manifest.json`): checked against the raw bytes during
    /// ingest, with the outcome added to `meta` as `manifest`.
    pub manifest: Vec<ManifestEntry>,
}

/// One entry of a harness's file manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestEntry {
    /// Path relative to the snapshot root.
    pub rel: String,
    /// Lowercase hex SHA-256 of the raw (unscrubbed) bytes.
    pub sha256: String,
    pub bytes: Option<u64>,
}

/// The record field holding a harness's metadata object.
pub fn meta_key(harness: &str) -> &'static str {
    match harness {
        "harbor" => "harbor",
        "codex" => "codex",
        _ => "claude",
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Usage {
    pub input: u64,
    pub cache_read: u64,
    pub cache_write: u64,
    pub output: u64,
}

/// A file after scrubbing and hashing.
#[derive(Debug, Clone)]
pub struct Entry {
    pub rel: String,
    pub role: &'static str,
    pub mtime: Option<String>,
    pub blob: Cid,
    pub size: u64,
}

/// Summed scrub counts for the record.
#[derive(Debug, Clone, Default)]
pub struct ScrubTotals {
    pub instances: u64,
    pub unique: u64,
    pub kinds: Vec<String>,
}

/// The record value: `$type`, the metadata fields that are present (absent
/// optional fields are omitted, never null), `files` sorted by path,
/// `scrub`, optional `prev`, `createdAt`. Integers that exceed i64 are
/// clamped (cannot happen in practice).
pub fn record(
    trace: &Trace,
    machine: &str,
    author: &str,
    entries: &[Entry],
    scrub: &ScrubTotals,
    prev: Option<Cid>,
    created_at: &str,
) -> Value {
    let mut map = BTreeMap::new();
    let text = |s: &str| Value::Text(s.to_owned());
    map.insert("$type".to_owned(), text(TYPE));
    map.insert("kind".to_owned(), text(trace.kind));
    map.insert("harness".to_owned(), text(trace.harness));
    let optional = [
        ("sessionId", &trace.session_id),
        ("parentSessionId", &trace.parent_session_id),
        ("taskName", &trace.task_name),
        ("trialName", &trace.trial_name),
        ("agent", &trace.agent),
        ("cwd", &trace.cwd),
        ("repo", &trace.repo),
        ("branch", &trace.branch),
    ];
    for (key, value) in optional {
        if let Some(value) = value {
            map.insert(key.to_owned(), text(value));
        }
    }
    // The lexicon types these as `datetime`; harness timestamps that are not
    // RFC 3339 with an offset (e.g. naive Python isoformat) are omitted here
    // (the source files themselves are archived as blobs).
    for (key, value) in [
        ("startedAt", &trace.started_at),
        ("endedAt", &trace.ended_at),
    ] {
        if let Some(value) = value.as_deref().filter(|v| is_datetime(v)) {
            map.insert(key.to_owned(), text(value));
        }
    }
    if !trace.models.is_empty() {
        map.insert(
            "models".to_owned(),
            Value::Array(trace.models.iter().map(|m| text(m)).collect()),
        );
    }
    if !machine.is_empty() {
        map.insert("machine".to_owned(), text(machine));
    }
    if !author.is_empty() {
        map.insert("author".to_owned(), text(author));
    }
    if let Some(usage) = &trace.usage {
        let mut u = BTreeMap::new();
        u.insert("input".to_owned(), int(usage.input));
        u.insert("cacheRead".to_owned(), int(usage.cache_read));
        u.insert("cacheWrite".to_owned(), int(usage.cache_write));
        u.insert("output".to_owned(), int(usage.output));
        map.insert("usage".to_owned(), Value::Map(u));
    }
    let mut report = BTreeMap::new();
    report.insert("scrubber".to_owned(), text(SCRUBBER));
    report.insert("instances".to_owned(), int(scrub.instances));
    report.insert("unique".to_owned(), int(scrub.unique));
    if !scrub.kinds.is_empty() {
        report.insert(
            "kinds".to_owned(),
            Value::Array(scrub.kinds.iter().map(|k| text(k)).collect()),
        );
    }
    map.insert("scrub".to_owned(), Value::Map(report));

    // Sorted by path (bytewise), unique paths: a stable sort keeps the first
    // of any duplicates, which callers should never produce.
    let mut sorted: Vec<&Entry> = entries.iter().collect();
    sorted.sort_by(|a, b| a.rel.as_bytes().cmp(b.rel.as_bytes()));
    sorted.dedup_by(|a, b| a.rel == b.rel);
    let files = sorted
        .into_iter()
        .map(|e| {
            let mut f = BTreeMap::new();
            f.insert("path".to_owned(), text(&e.rel));
            f.insert("blob".to_owned(), Value::Link(e.blob));
            f.insert("size".to_owned(), int(e.size));
            if let Some(mtime) = &e.mtime {
                f.insert("mtime".to_owned(), text(mtime));
            }
            f.insert("role".to_owned(), text(e.role));
            Value::Map(f)
        })
        .collect();
    map.insert("files".to_owned(), Value::Array(files));
    if let Some(prev) = prev {
        map.insert("prev".to_owned(), Value::Link(prev));
    }
    if !trace.meta.is_empty() {
        map.insert(
            meta_key(trace.harness).to_owned(),
            Value::Map(trace.meta.clone()),
        );
    }
    map.insert("createdAt".to_owned(), text(created_at));
    Value::Map(map)
}

fn int(n: u64) -> Value {
    Value::Int(i64::try_from(n).unwrap_or(i64::MAX))
}

/// Whether `s` is a lexicon `datetime`: RFC 3339 `YYYY-MM-DDTHH:MM:SS`, an
/// optional fraction, and `Z` or a `±HH:MM` offset (not `-00:00`).
pub fn is_datetime(s: &str) -> bool {
    let b = s.as_bytes();
    let digits = |r: std::ops::Range<usize>| -> Option<u32> {
        let part = b.get(r)?;
        part.iter()
            .all(u8::is_ascii_digit)
            .then(|| part.iter().fold(0, |n, d| n * 10 + u32::from(d - b'0')))
    };
    let fields = (|| {
        let shape = b.get(4) == Some(&b'-')
            && b.get(7) == Some(&b'-')
            && b.get(10) == Some(&b'T')
            && b.get(13) == Some(&b':')
            && b.get(16) == Some(&b':');
        shape.then_some(())?;
        Some((
            digits(5..7)?,
            digits(8..10)?,
            digits(11..13)?,
            digits(14..16)?,
            digits(17..19)?,
            digits(0..4)?,
        ))
    })();
    let Some((month, day, hour, minute, second, _year)) = fields else {
        return false;
    };
    if !(1..=12).contains(&month)
        || !(1..=31).contains(&day)
        || hour > 23
        || minute > 59
        || second > 60
    {
        return false;
    }
    let mut rest = &b[19..];
    if let Some(frac) = rest.strip_prefix(b".") {
        let n = frac.iter().take_while(|c| c.is_ascii_digit()).count();
        if n == 0 {
            return false;
        }
        rest = &frac[n..];
    }
    match rest {
        b"Z" => true,
        [sign @ (b'+' | b'-'), h1, h2, b':', m1, m2] => {
            let offset = [*h1, *h2, *m1, *m2];
            offset.iter().all(u8::is_ascii_digit)
                && (h1 - b'0') * 10 + (h2 - b'0') <= 23
                && (m1 - b'0') * 10 + (m2 - b'0') <= 59
                && !(*sign == b'-' && offset == *b"0000")
        }
        _ => false,
    }
}

/// Current UTC time as RFC 3339 with seconds precision (`…Z`).
pub fn now_rfc3339() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    rfc3339(secs)
}

/// RFC 3339 UTC (seconds) for a Unix time.
pub fn rfc3339(unix_seconds: u64) -> String {
    let days = unix_seconds / 86_400;
    let rem = unix_seconds % 86_400;
    let (y, m, d) = civil_from_days(days);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

/// Days since 1970-01-01 to a proleptic Gregorian (year, month, day), after
/// Howard Hinnant's `civil_from_days` (non-negative days only).
fn civil_from_days(days: u64) -> (u64, u64, u64) {
    let z = days + 719_468;
    let era = z / 146_097;
    let doe = z % 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + u64::from(m <= 2);
    (y, m, d)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cas::cid::Codec;

    fn cid(byte: u8, codec: Codec) -> Cid {
        Cid {
            codec,
            digest: [byte; 32],
        }
    }

    fn entry(rel: &str, byte: u8, size: u64, mtime: Option<&str>) -> Entry {
        Entry {
            rel: rel.to_owned(),
            role: "main",
            mtime: mtime.map(str::to_owned),
            blob: cid(byte, Codec::Raw),
            size,
        }
    }

    fn map(v: &Value) -> &BTreeMap<String, Value> {
        match v {
            Value::Map(m) => m,
            other => panic!("expected a map, got {other:?}"),
        }
    }

    fn text(s: &str) -> Value {
        Value::Text(s.to_owned())
    }

    fn minimal_trace() -> Trace {
        Trace {
            kind: "claude-session",
            harness: "claude-code",
            trace_id: "00000000-0000-0000-0000-000000000000".into(),
            ..Trace::default()
        }
    }

    #[test]
    fn minimal_record_omits_absent_fields() {
        let rec = record(
            &minimal_trace(),
            "",
            "",
            &[],
            &ScrubTotals::default(),
            None,
            "2026-01-01T00:00:00Z",
        );
        let m = map(&rec);
        let keys: Vec<&str> = m.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            ["$type", "createdAt", "files", "harness", "kind", "scrub"]
        );
        assert_eq!(m["$type"], text(TYPE));
        assert_eq!(m["kind"], text("claude-session"));
        assert_eq!(m["harness"], text("claude-code"));
        assert_eq!(m["files"], Value::Array(vec![]));
        assert_eq!(m["createdAt"], text("2026-01-01T00:00:00Z"));
        let scrub = map(&m["scrub"]);
        assert_eq!(scrub.len(), 3);
        assert_eq!(scrub["scrubber"], text(SCRUBBER));
        assert_eq!(scrub["instances"], Value::Int(0));
        assert_eq!(scrub["unique"], Value::Int(0));
        assert!(!m.values().any(|v| *v == Value::Null));
    }

    #[test]
    fn full_record_has_every_field() {
        let trace = Trace {
            kind: "harbor-trial",
            harness: "harbor",
            trace_id: "harbor:job/trial".into(),
            session_id: Some("s1".into()),
            parent_session_id: Some("p1".into()),
            task_name: Some("task".into()),
            trial_name: Some("trial".into()),
            agent: Some("agent".into()),
            models: vec!["model-a".into(), "model-b".into()],
            cwd: Some("/work".into()),
            repo: Some("example/repo".into()),
            branch: Some("main".into()),
            started_at: Some("2026-01-01T00:00:00Z".into()),
            ended_at: Some("2026-01-01T01:00:00Z".into()),
            usage: Some(Usage {
                input: 1,
                cache_read: 2,
                cache_write: 3,
                output: 4,
            }),
            files: vec![],
            source_path: PathBuf::from("/tmp/x"),
            meta: BTreeMap::from([("reward".to_owned(), Value::Text("1.0".into()))]),
            manifest: vec![],
        };
        let scrub = ScrubTotals {
            instances: 5,
            unique: 2,
            kinds: vec!["anthropic-oauth".into(), "aws-key".into()],
        };
        let prev = cid(9, Codec::DagCbor);
        let rec = record(
            &trace,
            "box",
            "someone@example.com",
            &[entry("a.jsonl", 1, 10, Some("2026-01-01T00:30:00Z"))],
            &scrub,
            Some(prev),
            "2026-01-02T00:00:00Z",
        );
        let m = map(&rec);
        for (k, v) in [
            ("sessionId", "s1"),
            ("parentSessionId", "p1"),
            ("taskName", "task"),
            ("trialName", "trial"),
            ("agent", "agent"),
            ("machine", "box"),
            ("author", "someone@example.com"),
            ("cwd", "/work"),
            ("repo", "example/repo"),
            ("branch", "main"),
            ("startedAt", "2026-01-01T00:00:00Z"),
            ("endedAt", "2026-01-01T01:00:00Z"),
            ("createdAt", "2026-01-02T00:00:00Z"),
        ] {
            assert_eq!(m[k], text(v), "{k}");
        }
        assert_eq!(
            m["models"],
            Value::Array(vec![text("model-a"), text("model-b")])
        );
        let usage = map(&m["usage"]);
        assert_eq!(usage["input"], Value::Int(1));
        assert_eq!(usage["cacheRead"], Value::Int(2));
        assert_eq!(usage["cacheWrite"], Value::Int(3));
        assert_eq!(usage["output"], Value::Int(4));
        let s = map(&m["scrub"]);
        assert_eq!(s["instances"], Value::Int(5));
        assert_eq!(s["unique"], Value::Int(2));
        assert_eq!(
            s["kinds"],
            Value::Array(vec![text("anthropic-oauth"), text("aws-key")])
        );
        assert_eq!(m["prev"], Value::Link(prev));
        // Harness metadata goes under the harness's key.
        let Value::Map(h) = &m["harbor"] else {
            panic!("{:?}", m.get("harbor"))
        };
        assert_eq!(h["reward"], Value::Text("1.0".into()));
        let Value::Array(files) = &m["files"] else {
            panic!()
        };
        let f = map(&files[0]);
        assert_eq!(f["path"], text("a.jsonl"));
        assert_eq!(f["blob"], Value::Link(cid(1, Codec::Raw)));
        assert_eq!(f["size"], Value::Int(10));
        assert_eq!(f["mtime"], text("2026-01-01T00:30:00Z"));
        assert_eq!(f["role"], text("main"));
        assert_eq!(m.len(), 22);
    }

    #[test]
    fn files_sorted_by_path_and_unique() {
        let entries = [
            entry("z/b.jsonl", 3, 3, None),
            entry("a.jsonl", 1, 1, None),
            entry("a/x.jsonl", 2, 2, None),
            entry("a.jsonl", 4, 4, None),
            entry("B.jsonl", 5, 5, None),
        ];
        let rec = record(
            &minimal_trace(),
            "",
            "",
            &entries,
            &ScrubTotals::default(),
            None,
            "t",
        );
        let Value::Array(files) = &map(&rec)["files"] else {
            panic!()
        };
        let paths: Vec<_> = files.iter().map(|f| map(f)["path"].clone()).collect();
        assert_eq!(
            paths,
            ["B.jsonl", "a.jsonl", "a/x.jsonl", "z/b.jsonl"].map(text)
        );
        // The first duplicate (by input order) wins; no mtime when absent.
        let a = map(&files[1]);
        assert_eq!(a["blob"], Value::Link(cid(1, Codec::Raw)));
        assert!(!a.contains_key("mtime"));
    }

    #[test]
    fn record_is_independent_of_entry_order() {
        let e1 = [entry("b", 2, 2, None), entry("a", 1, 1, None)];
        let e2 = [entry("a", 1, 1, None), entry("b", 2, 2, None)];
        let r = |e: &[Entry]| {
            record(
                &minimal_trace(),
                "m",
                "a",
                e,
                &ScrubTotals::default(),
                None,
                "t",
            )
        };
        assert_eq!(r(&e1), r(&e2));
    }

    #[test]
    fn huge_integers_clamp() {
        let rec = record(
            &minimal_trace(),
            "",
            "",
            &[entry("a", 1, u64::MAX, None)],
            &ScrubTotals {
                instances: u64::MAX,
                ..ScrubTotals::default()
            },
            None,
            "t",
        );
        let m = map(&rec);
        assert_eq!(map(&m["scrub"])["instances"], Value::Int(i64::MAX));
        let Value::Array(files) = &m["files"] else {
            panic!()
        };
        assert_eq!(map(&files[0])["size"], Value::Int(i64::MAX));
    }

    #[test]
    fn datetime_validation() {
        for good in [
            "2026-01-01T00:00:00Z",
            "2026-01-01T10:00:01.000Z",
            "2026-04-01T00:00:01.123456+00:00",
            "2026-04-01T00:00:01-05:30",
            "2016-12-31T23:59:60Z",
        ] {
            assert!(is_datetime(good), "{good}");
        }
        for bad in [
            "",
            "2026-04-01T00:00:01.123456",
            "2026-04-01 00:00:01Z",
            "2026-04-01t00:00:01Z",
            "2026-13-01T00:00:00Z",
            "2026-01-00T00:00:00Z",
            "2026-01-01T24:00:00Z",
            "2026-01-01T00:00:00.Z",
            "2026-01-01T00:00:00-00:00",
            "2026-01-01T00:00:00+0000",
            "2026-01-01T00:00:00Zjunk",
            "yesterday",
            "２026-01-01T00:00:00Z",
        ] {
            assert!(!is_datetime(bad), "{bad}");
        }
    }

    #[test]
    fn non_rfc3339_trace_times_are_omitted() {
        // Naive (offset-less) timestamps, as a Python harness may write, are
        // not lexicon datetimes, so the record leaves them out.
        let trace = Trace {
            started_at: Some("2026-04-01T00:00:01.123456".into()),
            ended_at: Some("2026-04-01T00:10:00Z".into()),
            ..minimal_trace()
        };
        let rec = record(&trace, "", "", &[], &ScrubTotals::default(), None, "t");
        let m = map(&rec);
        assert!(!m.contains_key("startedAt"));
        assert_eq!(m["endedAt"], text("2026-04-01T00:10:00Z"));
    }

    #[test]
    fn rfc3339_known_values() {
        assert_eq!(rfc3339(0), "1970-01-01T00:00:00Z");
        assert_eq!(rfc3339(86_399), "1970-01-01T23:59:59Z");
        assert_eq!(rfc3339(951_782_400), "2000-02-29T00:00:00Z");
        assert_eq!(rfc3339(951_868_800), "2000-03-01T00:00:00Z");
        assert_eq!(rfc3339(1_234_567_890), "2009-02-13T23:31:30Z");
        assert_eq!(rfc3339(4_107_542_399), "2100-02-28T23:59:59Z");
        assert_eq!(rfc3339(4_107_542_400), "2100-03-01T00:00:00Z");
        assert_eq!(rfc3339(253_402_300_799), "9999-12-31T23:59:59Z");
        assert_eq!(rfc3339(1_798_761_600), "2027-01-01T00:00:00Z");
    }

    #[test]
    fn rfc3339_days_are_contiguous() {
        // Walk day by day over 1970..2400 checking the calendar advances by
        // exactly one day each time, with correct month lengths and leap years.
        let leap =
            |y: u64| (y.is_multiple_of(4) && !y.is_multiple_of(100)) || y.is_multiple_of(400);
        let month_len = |y: u64, m: u64| match m {
            2 if leap(y) => 29,
            2 => 28,
            4 | 6 | 9 | 11 => 30,
            _ => 31,
        };
        let (mut y, mut m, mut d) = (1970, 1, 1);
        for day in 0..(430 * 366) {
            assert_eq!(civil_from_days(day), (y, m, d), "day {day}");
            d += 1;
            if d > month_len(y, m) {
                d = 1;
                m += 1;
                if m > 12 {
                    m = 1;
                    y += 1;
                }
            }
        }
    }

    #[test]
    fn now_is_well_formed_and_recent() {
        let now = now_rfc3339();
        assert_eq!(now.len(), 20);
        assert!(now.ends_with('Z'));
        assert_eq!(&now[4..5], "-");
        assert_eq!(&now[10..11], "T");
        assert!(now.as_str() > "2025-01-01T00:00:00Z");
    }
}

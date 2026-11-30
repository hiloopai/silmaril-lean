//! Claude Code transcripts under `~/.claude/projects/<slug>/`.
//!
//! A session is `<slug>/<session-id>.jsonl` plus, when present, the sibling
//! directory `<slug>/<session-id>/` with:
//! - `subagents/agent-<id>.jsonl` and `agent-<id>.meta.json` (role
//!   `subagent` / `meta`);
//! - `subagents/workflows/wf_<id>/journal.jsonl` (`workflow-journal`; records
//!   `{"type":"started","agentId","key","label","phase"}` and
//!   `{"type":"result","agentId","key","result"}`) and `agent-<id>.jsonl`
//!   (`workflow-agent`) with `.meta.json` (`meta`);
//! - `workflows/wf_<id>.json` (`workflow-run`) and `workflows/scripts/*.js`
//!   (`script`);
//! - `tool-results/*` (`tool-result`);
//! - anything else (`other`).
//!
//! Snapshot paths are relative to `<slug>/`, so the main file is
//! `<session-id>.jsonl` and the rest keep their `<session-id>/…` prefix.
//! Directories named `memory` at the slug level are not traces.
//!
//! Metadata, from the main file (read line by line as JSON; malformed lines
//! skipped): `sessionId`, the first non-null `cwd` and `gitBranch`, min/max
//! `timestamp` over all files of the session. Models: the distinct
//! `.message.model` of `type == "assistant"` records over all files, except
//! `<synthetic>`. Usage: over all files, dedupe assistant records by
//! `.message.id` (fall back to `requestId`), keeping the last record per id,
//! then sum `.message.usage.{input_tokens, cache_read_input_tokens,
//! cache_creation_input_tokens, output_tokens}`. Repo: the slug's cwd's git
//! `remote.origin.url` is NOT looked up (too slow); leave `repo` unset unless
//! `cwd` contains `/silmaril`, in which case `hiloopai/silmaril-lean`.
//! A session's `trace_id` is `claude:<session-id>`.

use super::snapshot::{SourceFile, Trace, Usage};
use miette::{IntoDiagnostic, Result, WrapErr, miette};
use serde_json::Value;
use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;
use walkdir::WalkDir;

/// Every session under `root` (sorted by path).
pub fn discover(root: &Path) -> Result<Vec<Trace>> {
    if !root.is_dir() {
        return Ok(Vec::new());
    }
    let mut mains = Vec::new();
    // `<root>/<slug>/<session-id>.jsonl`: depth 2, regular files only, so
    // `<slug>/memory/` is never entered; a top-level `memory` is skipped too.
    let walk = WalkDir::new(root)
        .min_depth(1)
        .max_depth(2)
        .follow_links(false)
        .sort_by_file_name()
        .into_iter()
        .filter_entry(|e| !(e.depth() == 1 && e.file_name() == "memory"));
    for entry in walk {
        let Ok(entry) = entry else { continue };
        if entry.depth() != 2 {
            continue;
        }
        // A non-UTF-8 stem cannot be a session id (and `session` would
        // reject it, failing the whole discovery): skip it.
        if entry.file_type().is_file()
            && entry.path().extension().is_some_and(|e| e == "jsonl")
            && entry.path().file_stem().and_then(|s| s.to_str()).is_some()
        {
            mains.push(entry.into_path());
        }
    }
    mains.sort();
    mains.iter().map(|m| session(m)).collect()
}

/// The session whose main file is `main_jsonl`.
pub fn session(main_jsonl: &Path) -> Result<Trace> {
    let stem = main_jsonl
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| miette!("not a session file: {}", main_jsonl.display()))?
        .to_string();
    let main_name = format!("{stem}.jsonl");
    let slug_dir = main_jsonl.parent().unwrap_or(Path::new("."));

    let mut files = vec![SourceFile {
        abs: main_jsonl.to_path_buf(),
        rel: main_name,
        role: "main",
        mtime: file_mtime(main_jsonl),
    }];
    let sibling = slug_dir.join(&stem);
    for (abs, inner) in walk_files(&sibling) {
        let role = role_for(&inner);
        files.push(SourceFile {
            mtime: file_mtime(&abs),
            abs,
            rel: format!("{stem}/{inner}"),
            role,
        });
    }
    files.sort_by(|a, b| a.rel.cmp(&b.rel));

    let mut session_id: Option<String> = None;
    let mut cwd: Option<String> = None;
    let mut branch: Option<String> = None;
    let mut version: Option<String> = None;
    let mut entrypoint: Option<String> = None;
    let mut times = TimeRange::default();
    let mut models = Models::default();
    let mut usage = ClaudeUsage::default();

    for f in &files {
        if !f.rel.ends_with(".jsonl") {
            continue;
        }
        let is_main = f.role == "main";
        for_each_json_line(&f.abs, |v| {
            times.see(v.get("timestamp"));
            if is_main {
                if session_id.is_none() {
                    session_id = str_field(&v, "sessionId");
                }
                if cwd.is_none() {
                    cwd = str_field(&v, "cwd");
                }
                if branch.is_none() {
                    branch = str_field(&v, "gitBranch");
                }
                if version.is_none() {
                    version = str_field(&v, "version");
                }
                if entrypoint.is_none() {
                    entrypoint = str_field(&v, "entrypoint");
                }
            }
            if v.get("type").and_then(Value::as_str) == Some("assistant") {
                let message = v.get("message");
                if let Some(m) = message.and_then(|m| m.get("model")).and_then(Value::as_str)
                    && m != "<synthetic>"
                {
                    models.add(m);
                }
                usage.see(&v);
            }
        })
        .wrap_err_with(|| format!("reading {}", f.abs.display()))?;
    }

    let repo = cwd
        .as_deref()
        .filter(|c| c.contains("/silmaril"))
        .map(|_| "hiloopai/silmaril-lean".to_string());
    // The `claude` object: CLI version and entry point, and how much of the
    // session ran in subagents and workflows.
    let count = |role: &str| {
        files
            .iter()
            .filter(|f| f.role == role && f.rel.ends_with(".jsonl"))
            .count() as i64
    };
    let mut meta = std::collections::BTreeMap::new();
    for (k, v) in [("cliVersion", &version), ("entrypoint", &entrypoint)] {
        if let Some(v) = v {
            meta.insert(k.to_owned(), crate::cas::dagcbor::Value::Text(v.clone()));
        }
    }
    for (k, n) in [
        ("subagents", count("subagent")),
        ("workflowAgents", count("workflow-agent")),
        ("workflows", count("workflow-journal")),
    ] {
        meta.insert(k.to_owned(), crate::cas::dagcbor::Value::Int(n));
    }
    Ok(Trace {
        meta,
        kind: "claude-session",
        harness: "claude-code",
        trace_id: format!("claude:{stem}"),
        session_id: Some(session_id.unwrap_or(stem)),
        models: models.0,
        cwd,
        repo,
        branch,
        started_at: times.min,
        ended_at: times.max,
        usage: usage.total(),
        files,
        source_path: main_jsonl.to_path_buf(),
        ..Trace::default()
    })
}

/// The role of a file inside the session's sibling directory, given its
/// '/'-separated path relative to that directory.
fn role_for(inner: &str) -> &'static str {
    let parts: Vec<&str> = inner.split('/').collect();
    let name = parts.last().copied().unwrap_or("");
    let is_agent_jsonl = name.starts_with("agent-") && name.ends_with(".jsonl");
    let is_meta = name.starts_with("agent-") && name.ends_with(".meta.json");
    match parts.as_slice() {
        ["subagents", _] if is_agent_jsonl => "subagent",
        ["subagents", _] if is_meta => "meta",
        ["subagents", "workflows", wf, "journal.jsonl"] if wf.starts_with("wf_") => {
            "workflow-journal"
        }
        ["subagents", "workflows", wf, _] if wf.starts_with("wf_") && is_agent_jsonl => {
            "workflow-agent"
        }
        ["subagents", "workflows", wf, _] if wf.starts_with("wf_") && is_meta => "meta",
        ["workflows", f] if f.starts_with("wf_") && f.ends_with(".json") => "workflow-run",
        ["workflows", "scripts", f] if f.ends_with(".js") => "script",
        ["tool-results", ..] if parts.len() >= 2 => "tool-result",
        _ => "other",
    }
}

/// Usage deduplicated by response id; records without any id are summed as-is.
#[derive(Default)]
struct ClaudeUsage {
    by_id: HashMap<String, Usage>,
    anonymous: Usage,
    any: bool,
}

impl ClaudeUsage {
    fn see(&mut self, record: &Value) {
        let message = record.get("message");
        let Some(u) = message
            .and_then(|m| m.get("usage"))
            .filter(|u| u.is_object())
        else {
            return;
        };
        let field = |k: &str| u.get(k).and_then(Value::as_u64).unwrap_or(0);
        let usage = Usage {
            input: field("input_tokens"),
            cache_read: field("cache_read_input_tokens"),
            cache_write: field("cache_creation_input_tokens"),
            output: field("output_tokens"),
        };
        self.any = true;
        let id = message
            .and_then(|m| m.get("id"))
            .and_then(Value::as_str)
            .or_else(|| record.get("requestId").and_then(Value::as_str));
        match id {
            Some(id) => {
                self.by_id.insert(id.to_string(), usage);
            }
            None => add_usage(&mut self.anonymous, &usage),
        }
    }

    fn total(&self) -> Option<Usage> {
        if !self.any {
            return None;
        }
        let mut total = self.anonymous;
        for u in self.by_id.values() {
            add_usage(&mut total, u);
        }
        Some(total)
    }
}

fn add_usage(acc: &mut Usage, u: &Usage) {
    acc.input = acc.input.saturating_add(u.input);
    acc.cache_read = acc.cache_read.saturating_add(u.cache_read);
    acc.cache_write = acc.cache_write.saturating_add(u.cache_write);
    acc.output = acc.output.saturating_add(u.output);
}

// ---------------------------------------------------------------------------
// Helpers shared with `codex` and `harbor`.
// ---------------------------------------------------------------------------

/// Distinct strings in first-appearance order.
#[derive(Default)]
pub(super) struct Models(pub(super) Vec<String>);

impl Models {
    pub(super) fn add(&mut self, m: &str) {
        if !m.is_empty() && !self.0.iter().any(|x| x == m) {
            self.0.push(m.to_string());
        }
    }
}

/// Min/max over RFC 3339 timestamp strings (compared lexicographically,
/// which is chronological for the UTC `…Z` forms the harnesses write).
#[derive(Default)]
pub(super) struct TimeRange {
    pub(super) min: Option<String>,
    pub(super) max: Option<String>,
}

impl TimeRange {
    pub(super) fn see(&mut self, v: Option<&Value>) {
        let Some(t) = v.and_then(Value::as_str).filter(|t| !t.is_empty()) else {
            return;
        };
        if self.min.as_deref().is_none_or(|m| t < m) {
            self.min = Some(t.to_string());
        }
        if self.max.as_deref().is_none_or(|m| t > m) {
            self.max = Some(t.to_string());
        }
    }
}

/// A non-empty string field of a JSON object.
pub(super) fn str_field(v: &Value, key: &str) -> Option<String> {
    v.get(key)
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
}

/// Calls `f` on each line of a JSONL file that parses as JSON, streaming
/// (one line in memory at a time). Malformed or non-UTF-8 lines are skipped.
/// A file that vanished or cannot be opened since it was listed (a live
/// session) yields no lines rather than failing discovery of every trace;
/// `ingest` then reports and skips the trace when it reads the file.
pub(super) fn for_each_json_line(path: &Path, mut f: impl FnMut(Value)) -> Result<()> {
    let file = match fs::File::open(path) {
        Ok(file) => file,
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::PermissionDenied
            ) =>
        {
            return Ok(());
        }
        Err(e) => return Err(e).into_diagnostic(),
    };
    let mut reader = BufReader::with_capacity(1 << 16, file);
    let mut line = Vec::new();
    loop {
        line.clear();
        let n = reader.read_until(b'\n', &mut line).into_diagnostic()?;
        if n == 0 {
            return Ok(());
        }
        let trimmed = line.trim_ascii();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(v) = serde_json::from_slice::<Value>(trimmed) {
            f(v);
        }
    }
}

/// The source modification time as RFC 3339 UTC (seconds).
pub(super) fn file_mtime(path: &Path) -> Option<String> {
    let modified = fs::symlink_metadata(path).ok()?.modified().ok()?;
    let secs = modified.duration_since(UNIX_EPOCH).ok()?.as_secs();
    Some(super::snapshot::rfc3339(secs))
}

/// Regular files under `dir` (recursively, not following symlinks), as
/// `(absolute path, '/'-separated path relative to dir)`, sorted by the
/// relative path. A missing directory yields nothing; entries whose names
/// are not UTF-8 are skipped.
pub(super) fn walk_files(dir: &Path) -> Vec<(PathBuf, String)> {
    let mut out = Vec::new();
    if !dir.is_dir() {
        return out;
    }
    for entry in WalkDir::new(dir).min_depth(1).follow_links(false) {
        let Ok(entry) = entry else { continue };
        if !entry.file_type().is_file() {
            continue;
        }
        let Ok(rel) = entry.path().strip_prefix(dir) else {
            continue;
        };
        let mut parts = Vec::new();
        let mut ok = true;
        for c in rel.components() {
            match c.as_os_str().to_str() {
                Some(s) => parts.push(s),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && !parts.is_empty() {
            let rel = parts.join("/");
            out.push((entry.into_path(), rel));
        }
    }
    out.sort_by(|a, b| a.1.cmp(&b.1));
    out
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    /// A fresh, empty directory under the system temp dir, removed on drop.
    pub(in crate::traces) struct TempDir(pub PathBuf);

    impl TempDir {
        pub fn new(tag: &str) -> Self {
            static N: AtomicU32 = AtomicU32::new(0);
            let n = N.fetch_add(1, Ordering::Relaxed);
            let p =
                std::env::temp_dir().join(format!("sil-traces-{tag}-{}-{n}", std::process::id()));
            let _ = fs::remove_dir_all(&p);
            fs::create_dir_all(&p).unwrap();
            TempDir(p)
        }
        pub fn write(&self, rel: &str, content: &str) -> PathBuf {
            let p = self.0.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(&p, content).unwrap();
            p
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const SID: &str = "11111111-2222-3333-4444-555555555555";

    fn assistant(ts: &str, id: &str, model: &str, i: u64, cr: u64, cw: u64, o: u64) -> String {
        format!(
            r#"{{"type":"assistant","timestamp":"{ts}","sessionId":"{SID}","requestId":"req_{id}","message":{{"id":"{id}","model":"{model}","usage":{{"input_tokens":{i},"cache_read_input_tokens":{cr},"cache_creation_input_tokens":{cw},"output_tokens":{o}}}}}}}"#
        )
    }

    /// A slug with one full session, one bare session and a memory dir.
    fn fixture() -> TempDir {
        let t = TempDir::new("claude");
        let slug = "-Users-someone-src-silmaril";
        let main = [
            r#"{"type":"summary","summary":"x"}"#.to_string(),
            format!(
                r#"{{"type":"user","timestamp":"2026-01-01T10:00:01.000Z","sessionId":"{SID}","cwd":null,"gitBranch":null}}"#
            ),
            format!(
                r#"{{"type":"user","timestamp":"2026-01-01T10:00:02.000Z","sessionId":"{SID}","cwd":"/Users/someone/src/silmaril","gitBranch":"main"}}"#
            ),
            "this is not json {".to_string(),
            // Same message id streamed twice: only the last counts.
            assistant("2026-01-01T10:00:03.000Z", "msg_A", "claude-opus-4", 1, 2, 3, 4),
            assistant("2026-01-01T10:00:04.000Z", "msg_A", "claude-opus-4", 10, 20, 30, 40),
            r#"{"type":"user","timestamp":"2026-01-01T10:00:05.000Z","cwd":"/elsewhere","gitBranch":"other"}"#.to_string(),
            assistant("2026-01-01T10:00:06.000Z", "msg_S", "<synthetic>", 0, 0, 0, 0),
            // No message.id: falls back to requestId.
            r#"{"type":"assistant","timestamp":"2026-01-01T10:00:07.000Z","requestId":"req_Z","message":{"model":"claude-opus-4","usage":{"input_tokens":100,"output_tokens":1}}}"#.to_string(),
            r#"{"type":"assistant","timestamp":"2026-01-01T10:00:08.000Z","requestId":"req_Z","message":{"model":"claude-opus-4","usage":{"input_tokens":200,"output_tokens":2}}}"#.to_string(),
        ]
        .join("\n");
        t.write(&format!("{slug}/{SID}.jsonl"), &format!("{main}\n"));
        let sub = assistant(
            "2025-12-31T23:59:59.000Z",
            "msg_B",
            "claude-haiku-4",
            5,
            0,
            0,
            5,
        );
        t.write(
            &format!("{slug}/{SID}/subagents/agent-a1.jsonl"),
            &format!("{sub}\n\n"),
        );
        t.write(
            &format!("{slug}/{SID}/subagents/agent-a1.meta.json"),
            r#"{"agentType":"x"}"#,
        );
        t.write(
            &format!("{slug}/{SID}/subagents/workflows/wf_abc/journal.jsonl"),
            concat!(
                r#"{"type":"started","agentId":"w1","key":"k","label":"impl","phase":"p"}"#,
                "\n",
                r#"{"type":"result","agentId":"w1","key":"k","result":"ok"}"#,
                "\n"
            ),
        );
        // Re-reports msg_A (e.g. a resumed copy): still deduped across files.
        let wf = [
            assistant(
                "2026-01-01T11:00:00.000Z",
                "msg_C",
                "claude-sonnet-4",
                7,
                0,
                0,
                7,
            ),
            assistant(
                "2026-01-01T10:00:04.000Z",
                "msg_A",
                "claude-opus-4",
                10,
                20,
                30,
                40,
            ),
        ]
        .join("\n");
        t.write(
            &format!("{slug}/{SID}/subagents/workflows/wf_abc/agent-w1.jsonl"),
            &wf,
        );
        t.write(
            &format!("{slug}/{SID}/subagents/workflows/wf_abc/agent-w1.meta.json"),
            "{}",
        );
        t.write(&format!("{slug}/{SID}/workflows/wf_abc.json"), "{}");
        t.write(&format!("{slug}/{SID}/workflows/scripts/run.js"), "// js");
        t.write(&format!("{slug}/{SID}/tool-results/toolu_1.txt"), "out");
        t.write(&format!("{slug}/{SID}/notes.bin"), "x");
        // A second, bare session in another slug, and memory dirs to skip.
        t.write(
            "-Users-someone-other/22222222-0000-0000-0000-000000000000.jsonl",
            "{\"type\":\"user\",\"timestamp\":\"2026-02-01T00:00:00Z\",\"cwd\":\"/tmp/x\"}\n",
        );
        t.write(&format!("{slug}/memory/MEMORY.md"), "- note");
        t.write(&format!("{slug}/memory/old.jsonl"), "{}");
        t.write("memory/also.jsonl", "{}");
        t
    }

    #[test]
    fn discover_finds_sessions_sorted_and_skips_memory() {
        let t = fixture();
        let traces = discover(&t.0).unwrap();
        let ids: Vec<&str> = traces.iter().map(|t| t.trace_id.as_str()).collect();
        // Sorted by path: "-Users-someone-other" < "-Users-someone-src-silmaril".
        assert_eq!(
            ids,
            vec![
                "claude:22222222-0000-0000-0000-000000000000",
                &format!("claude:{SID}"),
            ]
        );
        assert!(
            traces
                .iter()
                .flat_map(|t| &t.files)
                .all(|f| !f.rel.contains("memory"))
        );
    }

    #[test]
    fn discover_missing_root_is_empty() {
        let t = TempDir::new("claude-missing");
        assert!(discover(&t.0.join("nope")).unwrap().is_empty());
    }

    #[test]
    fn session_roles_and_rel_paths() {
        let t = fixture();
        let tr = session(
            &t.0.join("-Users-someone-src-silmaril")
                .join(format!("{SID}.jsonl")),
        )
        .unwrap();
        let got: Vec<(String, &str)> = tr.files.iter().map(|f| (f.rel.clone(), f.role)).collect();
        let want: Vec<(String, &str)> = [
            (format!("{SID}.jsonl"), "main"),
            (format!("{SID}/notes.bin"), "other"),
            (format!("{SID}/subagents/agent-a1.jsonl"), "subagent"),
            (format!("{SID}/subagents/agent-a1.meta.json"), "meta"),
            (
                format!("{SID}/subagents/workflows/wf_abc/agent-w1.jsonl"),
                "workflow-agent",
            ),
            (
                format!("{SID}/subagents/workflows/wf_abc/agent-w1.meta.json"),
                "meta",
            ),
            (
                format!("{SID}/subagents/workflows/wf_abc/journal.jsonl"),
                "workflow-journal",
            ),
            (format!("{SID}/tool-results/toolu_1.txt"), "tool-result"),
            (format!("{SID}/workflows/scripts/run.js"), "script"),
            (format!("{SID}/workflows/wf_abc.json"), "workflow-run"),
        ]
        .into_iter()
        .collect();
        assert_eq!(got, want);
        assert!(
            tr.files
                .iter()
                .all(|f| f.abs.is_file() && f.mtime.is_some())
        );
        assert!(tr.files[0].mtime.as_ref().unwrap().ends_with('Z'));
    }

    #[test]
    fn session_metadata_models_and_usage() {
        let t = fixture();
        let main =
            t.0.join("-Users-someone-src-silmaril")
                .join(format!("{SID}.jsonl"));
        let tr = session(&main).unwrap();
        assert_eq!(tr.kind, "claude-session");
        assert_eq!(tr.harness, "claude-code");
        assert_eq!(tr.trace_id, format!("claude:{SID}"));
        assert_eq!(tr.session_id.as_deref(), Some(SID));
        assert_eq!(tr.cwd.as_deref(), Some("/Users/someone/src/silmaril"));
        assert_eq!(tr.branch.as_deref(), Some("main"));
        assert_eq!(tr.repo.as_deref(), Some("hiloopai/silmaril-lean"));
        // Min from the subagent file, max from the workflow agent file.
        assert_eq!(tr.started_at.as_deref(), Some("2025-12-31T23:59:59.000Z"));
        assert_eq!(tr.ended_at.as_deref(), Some("2026-01-01T11:00:00.000Z"));
        assert_eq!(
            tr.models,
            vec!["claude-opus-4", "claude-haiku-4", "claude-sonnet-4"]
        );
        // msg_A once (last: 10/20/30/40), req_Z once (last: 200/0/0/2),
        // msg_B 5/0/0/5, msg_C 7/0/0/7, synthetic 0.
        assert_eq!(
            tr.usage,
            Some(Usage {
                input: 222,
                cache_read: 20,
                cache_write: 30,
                output: 54
            })
        );
        assert_eq!(tr.source_path, main);
        assert!(tr.parent_session_id.is_none() && tr.agent.is_none());
    }

    #[test]
    fn bare_session_without_sibling_or_usage() {
        let t = fixture();
        let tr =
            session(&t.0.join("-Users-someone-other/22222222-0000-0000-0000-000000000000.jsonl"))
                .unwrap();
        assert_eq!(tr.files.len(), 1);
        assert_eq!(
            tr.files[0].rel,
            "22222222-0000-0000-0000-000000000000.jsonl"
        );
        assert_eq!(tr.files[0].role, "main");
        // No sessionId in the file: falls back to the file stem.
        assert_eq!(
            tr.session_id.as_deref(),
            Some("22222222-0000-0000-0000-000000000000")
        );
        assert_eq!(tr.cwd.as_deref(), Some("/tmp/x"));
        assert!(tr.repo.is_none() && tr.branch.is_none() && tr.usage.is_none());
        assert!(tr.models.is_empty());
        assert_eq!(tr.started_at, tr.ended_at);
    }

    #[cfg(unix)]
    #[test]
    fn symlinks_are_not_followed() {
        let t = fixture();
        let outside = t.write("outside/secret.txt", "x");
        let sib = t.0.join(format!("-Users-someone-src-silmaril/{SID}"));
        std::os::unix::fs::symlink(&outside, sib.join("link.txt")).unwrap();
        std::os::unix::fs::symlink(outside.parent().unwrap(), sib.join("linkdir")).unwrap();
        let tr = session(&t.0.join(format!("-Users-someone-src-silmaril/{SID}.jsonl"))).unwrap();
        assert!(tr.files.iter().all(|f| !f.rel.contains("link")));
    }

    #[test]
    fn role_for_edge_cases() {
        assert_eq!(role_for("subagents/agent-x.jsonl"), "subagent");
        assert_eq!(role_for("subagents/other.jsonl"), "other");
        assert_eq!(role_for("subagents/workflows/notwf/journal.jsonl"), "other");
        assert_eq!(role_for("workflows/scripts/a.py"), "other");
        assert_eq!(role_for("workflows/x.json"), "other");
        assert_eq!(role_for("tool-results/deep/x"), "tool-result");
    }

    #[test]
    fn malformed_and_non_utf8_lines_are_skipped() {
        let t = TempDir::new("claude-bad");
        let p = t.0.join("x.jsonl");
        let mut bytes =
            b"{\"a\":1}\n\xff\xfe garbage\n{broken\n\n  {\"a\":2}  \n{\"a\":3}".to_vec();
        bytes.extend_from_slice(b"\n");
        fs::write(&p, bytes).unwrap();
        let mut seen = Vec::new();
        for_each_json_line(&p, |v| seen.push(v["a"].as_u64().unwrap())).unwrap();
        assert_eq!(seen, vec![1, 2, 3]);
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_session_names_are_skipped_not_fatal() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let t = TempDir::new("claude-non-utf8");
        t.write(&format!("slug/{SID}.jsonl"), "{}\n");
        // Some filesystems (APFS) refuse non-UTF-8 names; then there is
        // nothing to skip, and discovery must still work.
        let _ = fs::write(t.0.join("slug").join(OsStr::from_bytes(b"\xff.jsonl")), "");
        let traces = discover(&t.0).unwrap();
        let ids: Vec<&str> = traces.iter().map(|t| t.trace_id.as_str()).collect();
        assert_eq!(ids, [format!("claude:{SID}")]);
    }

    #[test]
    fn vanished_file_does_not_fail_discovery() {
        // A file listed by the walk but gone before it is parsed yields no
        // lines; the session is still discovered (ingest then skips it).
        let t = TempDir::new("claude-vanished");
        let mut calls = 0;
        for_each_json_line(&t.0.join("gone.jsonl"), |_| calls += 1).unwrap();
        assert_eq!(calls, 0);
        let main = t.0.join("slug/33333333-0000-0000-0000-000000000000.jsonl");
        let tr = session(&main).unwrap();
        assert_eq!(tr.files.len(), 1);
        assert!(tr.started_at.is_none() && tr.usage.is_none());
    }
}

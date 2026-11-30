//! Codex rollouts: `~/.codex/sessions/YYYY/MM/DD/rollout-<ts>-<uuid>.jsonl`.
//! Each file is one trace (role `main`, snapshot path = its file name).
//!
//! Records are `{"timestamp","type","payload"}`:
//! - `session_meta`: `payload.{id, timestamp, cwd, cli_version, originator,
//!   model_provider, git.{branch, commit_hash, repository_url}}`;
//! - `turn_context`: `payload.model` (collect distinct, in order);
//! - `event_msg` with `payload.type == "token_count"`: `payload.info` may be
//!   null; otherwise `payload.info.total_token_usage.{input_tokens,
//!   cached_input_tokens, cache_write_input_tokens, output_tokens}` is
//!   cumulative, so take the last non-null one. Usage input is
//!   `input_tokens - cached_input_tokens` (Codex counts cached tokens inside
//!   input), cache_read = cached, cache_write = cache_write, output = output.
//!
//! Started/ended: min/max top-level `timestamp`. Repo: from
//! `repository_url`, reduced to `owner/name` for GitHub URLs. Branch from
//! git. `trace_id` is `codex:<id>`; if `session_meta` is missing, use the
//! uuid at the end of the file name.

use super::claude::{Models, TimeRange, file_mtime, for_each_json_line, str_field};
use super::snapshot::{SourceFile, Trace, Usage};
use miette::{Result, WrapErr, miette};
use serde_json::Value;
use std::path::Path;
use walkdir::WalkDir;

/// Every `rollout-*.jsonl` under `root` (any depth, not following symlinks),
/// sorted by path. A missing root yields nothing.
pub fn discover(root: &Path) -> Result<Vec<Trace>> {
    if !root.is_dir() {
        return Ok(Vec::new());
    }
    let mut paths = Vec::new();
    for entry in WalkDir::new(root).follow_links(false) {
        let Ok(entry) = entry else { continue };
        // Non-UTF-8 names are skipped: `rollout` rejects them, which would
        // fail the whole discovery.
        let Some(name) = entry.file_name().to_str() else {
            continue;
        };
        if entry.file_type().is_file() && name.starts_with("rollout-") && name.ends_with(".jsonl") {
            paths.push(entry.into_path());
        }
    }
    paths.sort();
    paths.iter().map(|p| rollout(p)).collect()
}

/// One rollout file as a trace (see the module docs).
pub fn rollout(path: &Path) -> Result<Trace> {
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| miette!("not a rollout file: {}", path.display()))?
        .to_string();

    let mut id: Option<String> = None;
    let mut cwd: Option<String> = None;
    let mut branch: Option<String> = None;
    let mut repo_url: Option<String> = None;
    let mut meta = std::collections::BTreeMap::new();
    let mut models = Models::default();
    let mut times = TimeRange::default();
    let mut usage: Option<Usage> = None;

    for_each_json_line(path, |v| {
        times.see(v.get("timestamp"));
        let payload = v.get("payload");
        match v.get("type").and_then(Value::as_str) {
            Some("session_meta") => {
                let Some(p) = payload else { return };
                if id.is_none() {
                    id = str_field(p, "id");
                }
                if cwd.is_none() {
                    cwd = str_field(p, "cwd");
                }
                for (k, key) in [
                    ("cliVersion", "cli_version"),
                    ("originator", "originator"),
                    ("modelProvider", "model_provider"),
                    ("source", "source"),
                ] {
                    if let Some(v) = str_field(p, key) {
                        meta.entry(k.to_owned())
                            .or_insert(crate::cas::dagcbor::Value::Text(v));
                    }
                }
                if let Some(git) = p.get("git") {
                    if branch.is_none() {
                        branch = str_field(git, "branch");
                    }
                    if repo_url.is_none() {
                        repo_url = str_field(git, "repository_url");
                    }
                }
            }
            Some("turn_context") => {
                if let Some(m) = payload.and_then(|p| p.get("model")).and_then(Value::as_str) {
                    models.add(m);
                }
            }
            Some("event_msg") => {
                let Some(p) = payload else { return };
                if p.get("type").and_then(Value::as_str) != Some("token_count") {
                    return;
                }
                let Some(total) = p
                    .get("info")
                    .and_then(|i| i.get("total_token_usage"))
                    .filter(|t| t.is_object())
                else {
                    return;
                };
                let field = |k: &str| total.get(k).and_then(Value::as_u64).unwrap_or(0);
                let cached = field("cached_input_tokens");
                usage = Some(Usage {
                    input: field("input_tokens").saturating_sub(cached),
                    cache_read: cached,
                    cache_write: field("cache_write_input_tokens"),
                    output: field("output_tokens"),
                });
            }
            _ => {}
        }
    })
    .wrap_err_with(|| format!("reading {}", path.display()))?;

    let id = id.unwrap_or_else(|| uuid_from_name(&name));
    Ok(Trace {
        meta,
        kind: "codex-session",
        harness: "codex",
        trace_id: format!("codex:{id}"),
        session_id: Some(id),
        models: models.0,
        cwd,
        repo: repo_url.as_deref().map(repo_name),
        branch,
        started_at: times.min,
        ended_at: times.max,
        usage,
        files: vec![SourceFile {
            abs: path.to_path_buf(),
            rel: name,
            role: "main",
            mtime: file_mtime(path),
        }],
        source_path: path.to_path_buf(),
        ..Trace::default()
    })
}

/// The uuid at the end of `rollout-<ts>-<uuid>.jsonl` (the last 36 characters
/// of the stem when they look like a uuid, else the whole stem).
fn uuid_from_name(name: &str) -> String {
    let stem = name.strip_suffix(".jsonl").unwrap_or(name);
    let n = stem.len();
    if n >= 36 && stem.is_char_boundary(n - 36) {
        let tail = &stem[n - 36..];
        let looks_like_uuid = tail.char_indices().all(|(i, c)| match i {
            8 | 13 | 18 | 23 => c == '-',
            _ => c.is_ascii_hexdigit(),
        });
        if looks_like_uuid {
            return tail.to_string();
        }
    }
    stem.to_string()
}

/// `owner/name` for GitHub remotes (https, ssh or scp-like); other URLs are
/// kept, minus any `user:password@` credentials.
fn repo_name(url: &str) -> String {
    let url = url.trim();
    let after_scheme = url.split_once("://").map_or(url, |(_, rest)| rest);
    // Drop userinfo (`git@`, `user:token@`) before the host.
    let host_path = match after_scheme.find('/') {
        Some(slash) => match after_scheme[..slash].rfind('@') {
            Some(at) => &after_scheme[at + 1..],
            None => after_scheme,
        },
        None => match after_scheme.rfind('@') {
            Some(at) => &after_scheme[at + 1..],
            None => after_scheme,
        },
    };
    let gh_path = host_path
        .strip_prefix("github.com/")
        .or_else(|| host_path.strip_prefix("github.com:"))
        .or_else(|| host_path.strip_prefix("www.github.com/"));
    if let Some(path) = gh_path {
        let path = path.trim_end_matches('/');
        let path = path.strip_suffix(".git").unwrap_or(path);
        let mut parts = path.split('/').filter(|s| !s.is_empty());
        if let (Some(owner), Some(name)) = (parts.next(), parts.next()) {
            return format!("{owner}/{name}");
        }
    }
    if host_path.len() == after_scheme.len() {
        url.to_string()
    } else {
        match url.split_once("://") {
            Some((scheme, _)) => format!("{scheme}://{host_path}"),
            None => host_path.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::claude::tests::TempDir;
    use super::*;

    const U1: &str = "0199aaaa-bbbb-7ccc-8ddd-eeeeeeeeeeee";
    const U2: &str = "0199ffff-0000-7111-8222-333333333333";

    #[cfg(unix)]
    #[test]
    fn non_utf8_names_are_skipped_not_fatal() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let t = TempDir::new("codex-non-utf8");
        t.write(
            &format!("2026/01/01/rollout-2026-01-01T00-00-00-{U1}.jsonl"),
            "",
        );
        let bad =
            t.0.join("2026/01/01")
                .join(OsStr::from_bytes(b"rollout-\xff.jsonl"));
        // Some filesystems (APFS) refuse non-UTF-8 names; then there is
        // nothing to skip, and discovery must still work.
        let _ = std::fs::write(&bad, "");
        let traces = discover(&t.0).unwrap();
        let ids: Vec<&str> = traces.iter().map(|t| t.trace_id.as_str()).collect();
        assert_eq!(ids, [format!("codex:{U1}")]);
    }

    fn fixture() -> TempDir {
        let t = TempDir::new("codex");
        let r1 = [
            format!(
                r#"{{"timestamp":"2026-03-01T09:00:00.100Z","type":"session_meta","payload":{{"id":"{U1}","timestamp":"2026-03-01T09:00:00Z","cwd":"/work/proj","cli_version":"0.50.0","originator":"codex_cli_rs","model_provider":"openai","git":{{"branch":"feat/x","commit_hash":"abc","repository_url":"git@github.com:someone/proj.git"}}}}}}"#
            ),
            r#"{"timestamp":"2026-03-01T09:00:01.000Z","type":"turn_context","payload":{"model":"gpt-5-codex"}}"#.into(),
            r#"{"timestamp":"2026-03-01T09:00:02.000Z","type":"event_msg","payload":{"type":"token_count","info":null}}"#.into(),
            r#"{"timestamp":"2026-03-01T09:00:03.000Z","type":"event_msg","payload":{"type":"token_count","info":{"total_token_usage":{"input_tokens":1000,"cached_input_tokens":600,"output_tokens":50},"last_token_usage":{"input_tokens":1000}}}}"#.into(),
            "garbage line".into(),
            r#"{"timestamp":"2026-03-01T09:00:04.000Z","type":"turn_context","payload":{"model":"gpt-5"}}"#.into(),
            r#"{"timestamp":"2026-03-01T09:00:05.000Z","type":"turn_context","payload":{"model":"gpt-5-codex"}}"#.into(),
            r#"{"timestamp":"2026-03-01T09:00:06.000Z","type":"event_msg","payload":{"type":"token_count","info":{"total_token_usage":{"input_tokens":2500,"cached_input_tokens":2000,"cache_write_input_tokens":7,"output_tokens":120}}}}"#.into(),
            // A later null info does not reset the cumulative total.
            r#"{"timestamp":"2026-03-01T09:00:07.000Z","type":"event_msg","payload":{"type":"token_count","info":null}}"#.into(),
            r#"{"timestamp":"2026-03-01T09:00:08.000Z","type":"response_item","payload":{"type":"message"}}"#.into(),
        ]
        .join("\n");
        t.write(
            &format!("2026/03/01/rollout-2026-03-01T09-00-00-{U1}.jsonl"),
            &r1,
        );
        // No session_meta, and only null token counts.
        let r2 = [
            r#"{"timestamp":"2026-02-28T23:00:00Z","type":"turn_context","payload":{"model":"o4-mini"}}"#,
            r#"{"timestamp":"2026-02-28T23:00:01Z","type":"event_msg","payload":{"type":"token_count","info":null}}"#,
        ]
        .join("\n");
        t.write(
            &format!("2026/02/28/rollout-2026-02-28T23-00-00-{U2}.jsonl"),
            &r2,
        );
        t.write("2026/02/28/notes.jsonl", "{}");
        t
    }

    #[test]
    fn discover_sorted_by_path() {
        let t = fixture();
        let traces = discover(&t.0).unwrap();
        let ids: Vec<&str> = traces.iter().map(|t| t.trace_id.as_str()).collect();
        assert_eq!(ids, vec![format!("codex:{U2}"), format!("codex:{U1}")]);
        assert!(discover(&t.0.join("missing")).unwrap().is_empty());
    }

    #[test]
    fn rollout_metadata_and_cumulative_usage() {
        let t = fixture();
        let p =
            t.0.join(format!("2026/03/01/rollout-2026-03-01T09-00-00-{U1}.jsonl"));
        let tr = rollout(&p).unwrap();
        assert_eq!(tr.kind, "codex-session");
        assert_eq!(tr.harness, "codex");
        assert_eq!(tr.trace_id, format!("codex:{U1}"));
        assert_eq!(tr.session_id.as_deref(), Some(U1));
        assert_eq!(tr.cwd.as_deref(), Some("/work/proj"));
        assert_eq!(tr.branch.as_deref(), Some("feat/x"));
        assert_eq!(tr.repo.as_deref(), Some("someone/proj"));
        assert_eq!(tr.models, vec!["gpt-5-codex", "gpt-5"]);
        assert_eq!(tr.started_at.as_deref(), Some("2026-03-01T09:00:00.100Z"));
        assert_eq!(tr.ended_at.as_deref(), Some("2026-03-01T09:00:08.000Z"));
        // Last non-null cumulative total; input excludes cached.
        assert_eq!(
            tr.usage,
            Some(Usage {
                input: 500,
                cache_read: 2000,
                cache_write: 7,
                output: 120
            })
        );
        assert_eq!(tr.files.len(), 1);
        assert_eq!(
            tr.files[0].rel,
            format!("rollout-2026-03-01T09-00-00-{U1}.jsonl")
        );
        assert_eq!(tr.files[0].role, "main");
        assert!(tr.files[0].mtime.is_some());
        assert_eq!(tr.source_path, p);
    }

    #[test]
    fn rollout_without_meta_or_usage() {
        let t = fixture();
        let p =
            t.0.join(format!("2026/02/28/rollout-2026-02-28T23-00-00-{U2}.jsonl"));
        let tr = rollout(&p).unwrap();
        assert_eq!(tr.trace_id, format!("codex:{U2}"));
        assert_eq!(tr.session_id.as_deref(), Some(U2));
        assert_eq!(tr.usage, None);
        assert_eq!(tr.models, vec!["o4-mini"]);
        assert!(tr.cwd.is_none() && tr.repo.is_none() && tr.branch.is_none());
    }

    #[test]
    fn uuid_fallback() {
        assert_eq!(
            uuid_from_name(&format!("rollout-2026-01-01T00-00-00-{U1}.jsonl")),
            U1
        );
        assert_eq!(uuid_from_name("rollout-short.jsonl"), "rollout-short");
    }

    #[test]
    fn repo_names() {
        assert_eq!(
            repo_name("https://github.com/hiloopai/silmaril-lean.git"),
            "hiloopai/silmaril-lean"
        );
        assert_eq!(
            repo_name("https://github.com/hiloopai/silmaril-lean"),
            "hiloopai/silmaril-lean"
        );
        assert_eq!(
            repo_name("git@github.com:hiloopai/silmaril-lean.git"),
            "hiloopai/silmaril-lean"
        );
        assert_eq!(
            repo_name("ssh://git@github.com/hiloopai/silmaril-lean.git"),
            "hiloopai/silmaril-lean"
        );
        assert_eq!(
            repo_name(&format!(
                "https://user:{}@github.com/o/n.git",
                "A".repeat(16)
            )),
            "o/n"
        );
        assert_eq!(
            repo_name("https://gitlab.com/o/n.git"),
            "https://gitlab.com/o/n.git"
        );
        assert_eq!(
            repo_name(&format!(
                "https://user:{}@gitlab.com/o/n.git",
                "A".repeat(16)
            )),
            "https://gitlab.com/o/n.git"
        );
        assert_eq!(repo_name("git@gitlab.com:o/n.git"), "gitlab.com:o/n.git");
    }
}

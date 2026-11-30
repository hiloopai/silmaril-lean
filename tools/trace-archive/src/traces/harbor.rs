//! Harbor traces.
//!
//! A Harbor root (e.g. `.context/harbor-traces`, or a directory of prized
//! Harbor runs) is read in three layers, every file of each going to the
//! CAS:
//!
//! - **Experiments** (`kind` `harbor-experiment`, `trace_id`
//!   `harbor-experiment:<dir>`): each top-level directory. A structured
//!   experiment (`<date>-<name>/` with `manifest.json`, `results.{jsonl,csv,
//!   md}`, `records/<run>.json`, `completion-curves/`, launch logs and
//!   `runs/`) contributes its files outside `runs/`; an ad-hoc one (author
//!   work, historical pilots, tarballs) contributes all of them. A loose
//!   top-level file is an experiment of its own.
//! - **Runs** (`kind` `harbor-run`, `trace_id`
//!   `harbor-run:<experiment>/<run>`): each `runs/<run>/` (`plan.json`, and
//!   `artifacts/` with `summary.json`, `status.json`, `trace-manifest.json`,
//!   `runner.log` and the raw worker output). A top-level directory with a
//!   `plan.json` but no `runs/` (the older remote layout) is a run with no
//!   experiment, `harbor-run:<dir>`.
//! - **Harbor's own jobs and trials**, wherever they appear: a directory
//!   with `result.json`, `config.json` and at least one child directory with
//!   its own `result.json` is a job (`harbor-job`, `harbor:<path>`); those
//!   children are its trials (`harbor-trial`, `harbor:<path>/<trial>`).
//!   Paths are relative to the root.
//!
//! Metadata goes in the record's `harbor` object (see
//! `lexicons/vc/cov/traces/defs.json#harbor`) and the standard fields:
//! - for a run, from `records/<run>.json` (written by the experiment's
//!   reporter), falling back to `plan.json` and `artifacts/summary.json`:
//!   task, agent, model(s), provider, effort, guided, repetition, label,
//!   reward, success, criterion met, trial and worker status, estimated and
//!   actual cost, source commit, box, timeouts, start and finish times and
//!   token usage;
//! - for an experiment, from `manifest.json`: box, concurrency, source
//!   commit, task digest and run count, with times spanning its runs;
//! - for a trial, from `result.json`: task, agent and its version, model,
//!   times and reward.
//!
//! Rewards and costs are decimal text (records have no floats). Harbor's
//! `trace-manifest.json` (a run's, relative to `artifacts/`, or an
//! experiment's, relative to it) becomes the trace's [`Trace::manifest`],
//! checked against the raw bytes during ingest; a run also records whether
//! the manifest file hashes to the record's `trace_manifest_sha256`.

use super::claude::{file_mtime, str_field, walk_files};
use super::snapshot::{self, ManifestEntry, SourceFile, Trace, Usage};
use crate::cas::dagcbor::Value as Cbor;
use miette::Result;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use walkdir::WalkDir;

/// Every trace under `roots`, in a stable order: per root, experiments and
/// their runs (by directory name), then Harbor jobs and their trials (by
/// path). Missing roots are skipped.
pub fn discover(roots: &[&Path]) -> Result<Vec<Trace>> {
    let mut out = Vec::new();
    for root in roots {
        if !root.is_dir() {
            continue;
        }
        let mut children: Vec<PathBuf> = fs::read_dir(root)
            .map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()).collect())
            .unwrap_or_default();
        children.sort();
        for child in &children {
            let Ok(meta) = fs::symlink_metadata(child) else {
                continue;
            };
            let name = dir_name(child);
            if meta.is_file() {
                out.push(loose_file_trace(child, &name));
            } else if !meta.is_dir() || is_job(child) {
                continue;
            } else if child.join("runs").is_dir() {
                let runs = run_dirs(&child.join("runs"));
                out.push(experiment_trace(child, &name, true, &runs));
                for run in &runs {
                    out.push(run_trace(run, Some((child, &name))));
                }
            } else if is_regular(&child.join("plan.json")) {
                out.push(run_trace(child, None));
            } else {
                out.push(experiment_trace(child, &name, false, &[]));
            }
        }
        // Harbor's own jobs, at any depth.
        let mut jobs = BTreeMap::new();
        let mut it = WalkDir::new(root).follow_links(false).into_iter();
        while let Some(entry) = it.next() {
            let Ok(entry) = entry else { continue };
            if entry.file_type().is_dir() && is_job(entry.path()) {
                let id = rel_id(root, entry.path());
                jobs.insert(entry.into_path(), id);
                it.skip_current_dir();
            }
        }
        for (job, id) in &jobs {
            out.push(job_trace(job, id));
            for trial in trial_dirs(job) {
                out.push(trial_trace(job, id, &trial));
            }
        }
    }
    // Overlapping roots: keep each trace (by kind and source path) once, as
    // the first root that reached it names it.
    let mut seen = std::collections::HashSet::new();
    out.retain(|t| seen.insert((t.kind, t.source_path.clone())));
    Ok(out)
}

/// `dir` relative to `root`, '/'-separated; the directory's own name when
/// it is the root itself.
fn rel_id(root: &Path, dir: &Path) -> String {
    match dir.strip_prefix(root) {
        Ok(rel) if !rel.as_os_str().is_empty() => rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy())
            .collect::<Vec<_>>()
            .join("/"),
        _ => dir_name(dir),
    }
}

/// Child directories of `runs/`, sorted.
fn run_dirs(runs: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = fs::read_dir(runs)
        .map(|rd| {
            rd.filter_map(|e| e.ok())
                .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()))
                .map(|e| e.path())
                .collect()
        })
        .unwrap_or_default();
    out.sort();
    out
}

fn source_files(dir: &Path, skip_runs: bool) -> Vec<SourceFile> {
    walk_files(dir)
        .into_iter()
        .filter(|(_, rel)| !(skip_runs && rel.starts_with("runs/")))
        .map(|(abs, rel)| SourceFile {
            role: role_for(&rel),
            mtime: file_mtime(&abs),
            abs,
            rel,
        })
        .collect()
}

/// `trace-manifest.json` entries, with paths re-rooted under `prefix`;
/// entries under `runs/` are dropped when `skip_runs` (those files belong to
/// the run traces). Returns the entries and the manifest file's SHA-256.
fn read_manifest(
    path: &Path,
    prefix: &str,
    skip_runs: bool,
) -> (Vec<ManifestEntry>, Option<String>) {
    let Ok(bytes) = fs::read(path) else {
        return (Vec::new(), None);
    };
    let digest = {
        use sha2::Digest;
        data_encoding::HEXLOWER.encode(&sha2::Sha256::digest(&bytes))
    };
    let json: Value = serde_json::from_slice(&bytes).unwrap_or(Value::Null);
    let entries = json
        .get("files")
        .and_then(Value::as_array)
        .map(|files| {
            files
                .iter()
                .filter_map(|f| {
                    let rel = f.get("path")?.as_str()?;
                    if skip_runs && rel.starts_with("runs/") {
                        return None;
                    }
                    Some(ManifestEntry {
                        rel: format!("{prefix}{rel}"),
                        sha256: f.get("sha256")?.as_str()?.to_ascii_lowercase(),
                        bytes: f.get("bytes").and_then(Value::as_u64),
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    (entries, Some(digest))
}

/// Builds a `harbor` metadata object, skipping absent values.
#[derive(Default)]
struct Meta(BTreeMap<String, Cbor>);

impl Meta {
    fn text(&mut self, key: &str, v: Option<&str>) -> &mut Self {
        if let Some(v) = v.filter(|v| !v.is_empty()) {
            self.0.insert(key.to_owned(), Cbor::Text(v.to_owned()));
        }
        self
    }
    fn json_text(&mut self, key: &str, v: Option<&Value>) -> &mut Self {
        self.text(key, v.and_then(Value::as_str))
    }
    fn bool(&mut self, key: &str, v: Option<&Value>) -> &mut Self {
        if let Some(b) = v.and_then(Value::as_bool) {
            self.0.insert(key.to_owned(), Cbor::Bool(b));
        }
        self
    }
    fn int(&mut self, key: &str, v: Option<&Value>) -> &mut Self {
        if let Some(n) = v.and_then(|v| {
            v.as_i64()
                .or_else(|| v.as_f64().filter(|f| f.fract() == 0.0).map(|f| f as i64))
        }) {
            self.0.insert(key.to_owned(), Cbor::Int(n));
        }
        self
    }
    /// A JSON number as its decimal text (`1.0`, `0.206566`).
    fn decimal(&mut self, key: &str, v: Option<&Value>) -> &mut Self {
        if let Some(n) = v.filter(|v| v.is_number()) {
            self.0.insert(key.to_owned(), Cbor::Text(n.to_string()));
        }
        self
    }
}

fn unix_time(v: Option<&Value>) -> Option<String> {
    v.and_then(Value::as_f64)
        .filter(|t| t.is_finite() && *t >= 0.0)
        .map(|t| snapshot::rfc3339(t as u64))
}

/// Token usage from a Codex-style counter object, where `input_tokens`
/// includes the cached ones.
fn usage_of(u: Option<&Value>) -> Option<Usage> {
    let u = u?;
    let n = |k: &str| u.get(k).and_then(Value::as_u64);
    let input = n("input_tokens")?;
    let cached = n("cached_input_tokens").unwrap_or(0);
    Some(Usage {
        input: input.saturating_sub(cached),
        cache_read: cached,
        cache_write: n("cache_write_input_tokens").unwrap_or(0),
        output: n("output_tokens").unwrap_or(0),
    })
}

/// The `YYYY-MM-DD` of a `YYYYMMDD-…` experiment name.
fn name_date(name: &str) -> Option<String> {
    let d = name.get(..8)?;
    (d.bytes().all(|b| b.is_ascii_digit()) && name.as_bytes().get(8) == Some(&b'-'))
        .then(|| format!("{}-{}-{}", &d[..4], &d[4..6], &d[6..8]))
}

fn experiment_trace(dir: &Path, name: &str, structured: bool, runs: &[PathBuf]) -> Trace {
    let manifest_json = read_json(&dir.join("manifest.json"));
    let (manifest, _) = read_manifest(&dir.join("trace-manifest.json"), "", structured);
    let mut meta = Meta::default();
    meta.text("experiment", Some(name))
        .text("date", name_date(name).as_deref())
        .json_text("box", manifest_json.get("box"))
        .int("concurrency", manifest_json.get("concurrency"))
        .json_text("sourceCommit", manifest_json.get("source_commit"))
        .bool("sourceDirty", manifest_json.get("source_dirty"))
        .json_text("taskSha256", manifest_json.get("task_sha256"));
    if structured {
        meta.0
            .insert("runs".to_owned(), Cbor::Int(runs.len() as i64));
    }
    // Times span the runs' summaries.
    let summaries: Vec<Value> = runs
        .iter()
        .map(|r| read_json(&r.join("artifacts/summary.json")))
        .collect();
    let started = summaries
        .iter()
        .filter_map(|s| s.get("started_at_unix")?.as_f64())
        .fold(None, |a: Option<f64>, t| Some(a.map_or(t, |a| a.min(t))));
    let ended = summaries
        .iter()
        .filter_map(|s| s.get("finished_at_unix")?.as_f64())
        .fold(None, |a: Option<f64>, t| Some(a.map_or(t, |a| a.max(t))));
    let matrix = manifest_json.get("matrix");
    let mut models: Vec<String> = matrix
        .and_then(|m| m.get("models"))
        .and_then(Value::as_array)
        .map(|ms| {
            ms.iter()
                .filter_map(|m| {
                    m.as_str()
                        .map(str::to_owned)
                        .or_else(|| str_field(m, "model"))
                })
                .collect()
        })
        .unwrap_or_default();
    models.dedup();
    Trace {
        kind: "harbor-experiment",
        harness: "harbor",
        trace_id: format!("harbor-experiment:{name}"),
        task_name: matrix.and_then(|m| str_field(m, "task")),
        models,
        started_at: unix_time(started.map(Value::from).as_ref()),
        ended_at: unix_time(ended.map(Value::from).as_ref()),
        files: source_files(dir, structured),
        source_path: dir.to_path_buf(),
        meta: meta.0,
        manifest,
        ..Trace::default()
    }
}

fn loose_file_trace(path: &Path, name: &str) -> Trace {
    let mut meta = Meta::default();
    meta.text("experiment", Some(name))
        .text("date", name_date(name).as_deref());
    Trace {
        kind: "harbor-experiment",
        harness: "harbor",
        trace_id: format!("harbor-experiment:{name}"),
        files: vec![SourceFile {
            abs: path.to_path_buf(),
            rel: name.to_owned(),
            role: "artifact",
            mtime: file_mtime(path),
        }],
        source_path: path.to_path_buf(),
        meta: meta.0,
        ..Trace::default()
    }
}

/// A run directory: `runs/<run>/` of an experiment, or a bare run.
fn run_trace(dir: &Path, experiment: Option<(&Path, &str)>) -> Trace {
    let run = dir_name(dir);
    let record = experiment
        .map(|(e, _)| read_json(&e.join("records").join(format!("{run}.json"))))
        .unwrap_or(Value::Null);
    let summary = read_json(&dir.join("artifacts/summary.json"));
    let plan = match read_json(&dir.join("plan.json")) {
        Value::Null => summary.get("plan").cloned().unwrap_or(Value::Null),
        plan => plan,
    };
    let (manifest, manifest_sha) = read_manifest(
        &dir.join("artifacts/trace-manifest.json"),
        "artifacts/",
        false,
    );
    // Prefer the reporter's record; fall back to the plan and summary.
    let pick = |k_record: &str, k_plan: &str| {
        record
            .get(k_record)
            .filter(|v| !v.is_null())
            .or_else(|| plan.get(k_plan))
            .filter(|v| !v.is_null())
    };
    let mut meta = Meta::default();
    meta.text("experiment", experiment.map(|(_, n)| n))
        .text("run", Some(&run))
        .json_text("label", record.get("label"))
        .json_text("taskSha256", pick("task_sha256", "task_sha256"))
        .json_text("provider", pick("provider", "provider"))
        .json_text("effort", pick("requested_reasoning_effort", "effort"))
        .bool("guided", pick("guided", "guided"))
        .int("repetition", record.get("repetition"))
        .decimal("reward", record.get("reward"))
        .bool("success", record.get("whole_task_success"))
        .bool("criterionMet", record.get("criterion_met"))
        .json_text("trialStatus", record.get("trial_status"))
        .json_text(
            "workerState",
            record.get("worker_state").or_else(|| summary.get("state")),
        )
        .decimal(
            "estimatedCostUsd",
            record
                .get("estimated_model_cost")
                .and_then(|c| c.get("usd")),
        )
        .decimal("actualCostUsd", record.get("actual_model_charge_usd"))
        .json_text("sourceCommit", pick("source_commit", "source_commit"))
        .bool("sourceDirty", record.get("source_dirty"))
        .json_text("box", plan.get("box"))
        .int(
            "agentTimeoutSeconds",
            pick("agent_timeout_seconds", "agent_timeout_seconds"),
        )
        .json_text("harborVersion", plan.get("harbor_version"))
        .json_text("codexVersion", plan.get("codex_version"))
        .json_text("runtimeImage", record.get("runtime_image"));
    if let (Some(expected), Some(actual)) = (
        record.get("trace_manifest_sha256").and_then(Value::as_str),
        manifest_sha.as_deref(),
    ) {
        meta.0.insert(
            "traceManifestMatches".to_owned(),
            Cbor::Bool(expected.eq_ignore_ascii_case(actual)),
        );
    }
    let mut models: Vec<String> = Vec::new();
    for m in pick("model", "model")
        .and_then(Value::as_str)
        .into_iter()
        .chain(
            record
                .get("observed_session_models")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(Value::as_str),
        )
    {
        if !m.is_empty() && !models.iter().any(|x| x == m) {
            models.push(m.to_owned());
        }
    }
    let usage = usage_of(record.get("token_usage")).or_else(|| {
        usage_of(
            summary
                .get("calibration_report")
                .and_then(|c| c.get("token_usage")),
        )
    });
    let trace_id = match experiment {
        Some((_, e)) => format!("harbor-run:{e}/{run}"),
        None => format!("harbor-run:{run}"),
    };
    Trace {
        kind: "harbor-run",
        harness: "harbor",
        trace_id,
        parent_session_id: experiment.map(|(_, e)| format!("harbor-experiment:{e}")),
        task_name: pick("task", "task")
            .and_then(Value::as_str)
            .map(str::to_owned),
        trial_name: Some(run.clone()),
        agent: pick("agent", "agent")
            .and_then(Value::as_str)
            .map(str::to_owned),
        models,
        started_at: unix_time(summary.get("started_at_unix")),
        ended_at: unix_time(summary.get("finished_at_unix")),
        usage,
        files: source_files(dir, false),
        source_path: dir.to_path_buf(),
        meta: meta.0,
        manifest,
        ..Trace::default()
    }
}

fn is_regular(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.is_file())
}

fn is_job(dir: &Path) -> bool {
    is_regular(&dir.join("result.json"))
        && is_regular(&dir.join("config.json"))
        && !trial_dirs(dir).is_empty()
}

/// Child directories (not symlinks) holding a regular `result.json`, sorted.
fn trial_dirs(job: &Path) -> Vec<PathBuf> {
    let Ok(rd) = fs::read_dir(job) else {
        return Vec::new();
    };
    let mut out: Vec<PathBuf> = rd
        .filter_map(|e| e.ok())
        .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()))
        .map(|e| e.path())
        .filter(|p| is_regular(&p.join("result.json")))
        .collect();
    out.sort();
    out
}

/// `result.json` as JSON, or `Null` when missing or malformed.
fn read_json(path: &Path) -> Value {
    fs::read(path)
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok())
        .unwrap_or(Value::Null)
}

fn dir_name(dir: &Path) -> String {
    dir.file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn job_trace(job: &Path, id: &str) -> Trace {
    let result = read_json(&job.join("result.json"));
    let mut files = Vec::new();
    if let Ok(rd) = fs::read_dir(job) {
        for e in rd.filter_map(|e| e.ok()) {
            if !e.file_type().is_ok_and(|t| t.is_file()) {
                continue;
            }
            let Some(name) = e.file_name().to_str().map(str::to_string) else {
                continue;
            };
            let abs = e.path();
            files.push(SourceFile {
                role: role_for(&name),
                mtime: file_mtime(&abs),
                abs,
                rel: name,
            });
        }
    }
    files.sort_by(|a, b| a.rel.cmp(&b.rel));
    Trace {
        kind: "harbor-job",
        harness: "harbor",
        trace_id: format!("harbor:{id}"),
        session_id: str_field(&result, "id"),
        started_at: str_field(&result, "started_at"),
        ended_at: str_field(&result, "finished_at"),
        files,
        source_path: job.to_path_buf(),
        ..Trace::default()
    }
}

fn trial_trace(job: &Path, id: &str, trial: &Path) -> Trace {
    let result = read_json(&trial.join("result.json"));
    let job_result = read_json(&job.join("result.json"));
    let dir = dir_name(trial);
    let agent_info = result.get("agent_info").cloned().unwrap_or(Value::Null);
    let models = agent_info
        .get("model_info")
        .and_then(|m| str_field(m, "name"))
        .into_iter()
        .collect();
    let files = walk_files(trial)
        .into_iter()
        .map(|(abs, rel)| SourceFile {
            role: role_for(&rel),
            mtime: file_mtime(&abs),
            abs,
            rel,
        })
        .collect();
    Trace {
        kind: "harbor-trial",
        harness: "harbor",
        trace_id: format!("harbor:{id}/{dir}"),
        session_id: str_field(&result, "id"),
        parent_session_id: str_field(&job_result, "id"),
        task_name: str_field(&result, "task_name"),
        trial_name: str_field(&result, "trial_name").or(Some(dir)),
        agent: str_field(&agent_info, "name"),
        models,
        started_at: str_field(&result, "started_at"),
        ended_at: str_field(&result, "finished_at"),
        files,
        source_path: trial.to_path_buf(),
        meta: {
            let mut meta = Meta::default();
            meta.text("job", Some(id))
                .json_text("agentVersion", agent_info.get("version"))
                .json_text(
                    "provider",
                    agent_info.get("model_info").and_then(|m| m.get("provider")),
                )
                .decimal(
                    "reward",
                    result
                        .get("verifier_result")
                        .and_then(|v| v.get("rewards"))
                        .and_then(|r| r.get("reward")),
                )
                .json_text("taskChecksum", result.get("task_checksum"));
            if result.get("exception_info").is_some_and(|e| !e.is_null()) {
                meta.0.insert("exception".to_owned(), Cbor::Bool(true));
            }
            meta.0
        },
        ..Trace::default()
    }
}

/// Role of a file by its '/'-separated path relative to the trial (or job)
/// directory, checked in the order the module docs list them.
fn role_for(rel: &str) -> &'static str {
    match rel {
        "result.json" | "results.jsonl" | "results.csv" | "results.md" => "result",
        "artifacts/summary.json" | "artifacts/status.json" => "result",
        _ if rel.starts_with("records/") || rel.starts_with("completion-curves/") => "result",
        "config.json" | "plan.json" | "manifest.json" => "config",
        "trace-manifest.json" | "artifacts/trace-manifest.json" => "meta",
        _ if rel.ends_with(".log") => "log",
        "agent/trajectory.json" => "trajectory",
        _ if rel.starts_with("verifier/") => "verifier",
        _ if rel.starts_with("artifacts/") => "artifact",
        _ => "other",
    }
}

#[cfg(test)]
mod tests {
    use super::super::claude::tests::TempDir;
    use super::*;

    fn trial_result(task: &str, trial: &str, model: &str) -> String {
        format!(
            r#"{{"id":"tr-{trial}","task_name":"{task}","trial_name":"{trial}","started_at":"2026-04-01T00:00:01Z","finished_at":"2026-04-01T00:10:00Z","agent_info":{{"name":"codex","version":"1.0","model_info":{model}}},"verifier_result":{{"rewards":{{"reward":0.5}}}}}}"#
        )
    }

    fn fixture() -> TempDir {
        let t = TempDir::new("harbor");
        let job = "jobs/2026-04-01__00-00-00";
        t.write(&format!("{job}/config.json"), "{}");
        t.write(
            &format!("{job}/result.json"),
            r#"{"id":"job-uuid","started_at":"2026-04-01T00:00:00Z","finished_at":"2026-04-01T01:00:00Z","n_total_trials":2,"stats":{}}"#,
        );
        t.write(&format!("{job}/lock.json"), "{}");
        t.write(&format!("{job}/job.log"), "log");
        for (trial, task, model) in [
            (
                "hello__AbC",
                "hello",
                r#"{"name":"gpt-5","provider":"openai"}"#,
            ),
            ("world__XyZ", "world", "null"),
        ] {
            let d = format!("{job}/{trial}");
            t.write(
                &format!("{d}/result.json"),
                &trial_result(task, trial, model),
            );
            t.write(&format!("{d}/config.json"), "{}");
            t.write(&format!("{d}/trial.log"), "trial");
            t.write(&format!("{d}/agent/trajectory.json"), "{}");
            t.write(&format!("{d}/agent/codex.txt"), "txt");
            t.write(
                &format!("{d}/agent/sessions/2026/04/01/rollout-x.jsonl"),
                "{}",
            );
            t.write(&format!("{d}/verifier/test-stdout.txt"), "ok");
            t.write(&format!("{d}/verifier/reward.log"), "1");
            // Identical in both trials (deduplicated later, by the CAS).
            t.write(&format!("{d}/artifacts/shared.txt"), "same bytes");
        }
        // A child directory without result.json is not a trial.
        t.write(&format!("{job}/not-a-trial/readme.txt"), "x");
        // A directory with result.json + config.json but no trials is not a job.
        t.write("jobs/lonely/result.json", "{}");
        t.write("jobs/lonely/config.json", "{}");
        t
    }

    #[test]
    fn discover_job_and_trials() {
        let t = fixture();
        let traces = discover(&[&t.0, &t.0.join("missing")]).unwrap();
        let ids: Vec<(&str, &str)> = traces
            .iter()
            .map(|t| (t.kind, t.trace_id.as_str()))
            .collect();
        assert_eq!(
            ids,
            vec![
                // A top-level directory that is neither a job nor a run is an
                // (ad-hoc) experiment of all its files.
                ("harbor-experiment", "harbor-experiment:jobs"),
                ("harbor-job", "harbor:jobs/2026-04-01__00-00-00"),
                (
                    "harbor-trial",
                    "harbor:jobs/2026-04-01__00-00-00/hello__AbC"
                ),
                (
                    "harbor-trial",
                    "harbor:jobs/2026-04-01__00-00-00/world__XyZ"
                ),
            ]
        );
        assert!(traces.iter().all(|t| t.harness == "harbor"));
        // Overlapping roots name each trace once, by the first root.
        let both = discover(&[&t.0.join("jobs"), &t.0]).unwrap();
        let mut paths: Vec<_> = both.iter().map(|t| (t.kind, &t.source_path)).collect();
        let n = paths.len();
        paths.sort();
        paths.dedup();
        assert_eq!(paths.len(), n);
        assert!(
            both.iter()
                .any(|t| t.trace_id == "harbor:2026-04-01__00-00-00")
        );
    }

    #[test]
    fn nested_jobs_get_root_relative_ids_and_runs_are_caught() {
        let t = TempDir::new("harbor-nested");
        for run in ["run-a", "run-b"] {
            let job = t.0.join(run).join("artifacts/jobs/trial");
            let trial = job.join("task__X");
            fs::create_dir_all(&trial).unwrap();
            fs::write(job.join("result.json"), "{}").unwrap();
            fs::write(job.join("config.json"), "{}").unwrap();
            fs::write(trial.join("result.json"), trial_result("t", "task__X", "m")).unwrap();
        }
        let calib = t.0.join("calib/checks/check-001");
        fs::create_dir_all(&calib).unwrap();
        fs::write(calib.join("result.json"), "{}").unwrap();
        let traces = discover(&[t.0.as_path()]).unwrap();
        let ids: Vec<(&str, &str)> = traces
            .iter()
            .map(|t| (t.kind, t.trace_id.as_str()))
            .collect();
        assert_eq!(
            ids,
            vec![
                ("harbor-experiment", "harbor-experiment:calib"),
                ("harbor-experiment", "harbor-experiment:run-a"),
                ("harbor-experiment", "harbor-experiment:run-b"),
                ("harbor-job", "harbor:run-a/artifacts/jobs/trial"),
                ("harbor-trial", "harbor:run-a/artifacts/jobs/trial/task__X"),
                ("harbor-job", "harbor:run-b/artifacts/jobs/trial"),
                ("harbor-trial", "harbor:run-b/artifacts/jobs/trial/task__X"),
            ]
        );
        let calib = traces
            .iter()
            .find(|t| t.trace_id == "harbor-experiment:calib")
            .unwrap();
        assert_eq!(calib.files.len(), 1);
        assert_eq!(calib.files[0].rel, "checks/check-001/result.json");
    }

    #[test]
    fn run_traces_read_the_wrapper_plan_and_summary() {
        let t = TempDir::new("harbor-run-meta");
        let run = t.0.join("qwen-run");
        fs::create_dir_all(run.join("artifacts")).unwrap();
        fs::write(
            run.join("plan.json"),
            r#"{"task":"silmaril/frama-c-x","agent":"codex","model":"qwen/qwen3.5-9b"}"#,
        )
        .unwrap();
        fs::write(
            run.join("artifacts/summary.json"),
            r#"{"started_at_unix":1790813748.27,"finished_at_unix":1790813846.46,
               "calibration_report":{"token_usage":{"input_tokens":100,"cached_input_tokens":60,
               "cache_write_input_tokens":0,"output_tokens":7}}}"#,
        )
        .unwrap();
        let oracle = t.0.join("oracle-run");
        fs::create_dir_all(&oracle).unwrap();
        fs::write(
            oracle.join("plan.json"),
            r#"{"task":"t","agent":"oracle","model":null}"#,
        )
        .unwrap();
        let traces = discover(&[t.0.as_path()]).unwrap();
        let q = traces
            .iter()
            .find(|t| t.trace_id == "harbor-run:qwen-run")
            .unwrap();
        assert_eq!(q.task_name.as_deref(), Some("silmaril/frama-c-x"));
        assert_eq!(q.agent.as_deref(), Some("codex"));
        assert_eq!(q.models, ["qwen/qwen3.5-9b"]);
        assert_eq!(q.started_at.as_deref(), Some("2026-10-01T00:15:48Z"));
        assert_eq!(q.ended_at.as_deref(), Some("2026-10-01T00:17:26Z"));
        assert_eq!(
            q.usage,
            Some(Usage {
                input: 40,
                cache_read: 60,
                cache_write: 0,
                output: 7
            })
        );
        let o = traces
            .iter()
            .find(|t| t.trace_id == "harbor-run:oracle-run")
            .unwrap();
        assert_eq!(o.agent.as_deref(), Some("oracle"));
        assert!(o.models.is_empty() && o.usage.is_none() && o.started_at.is_none());
    }

    #[test]
    fn job_trace_has_only_top_level_files() {
        let t = fixture();
        let traces = discover(&[&t.0]).unwrap();
        let job = traces.iter().find(|t| t.kind == "harbor-job").unwrap();
        let files: Vec<(&str, &str)> = job.files.iter().map(|f| (f.rel.as_str(), f.role)).collect();
        assert_eq!(
            files,
            vec![
                ("config.json", "config"),
                ("job.log", "log"),
                ("lock.json", "other"),
                ("result.json", "result"),
            ]
        );
        assert_eq!(job.session_id.as_deref(), Some("job-uuid"));
        assert_eq!(job.started_at.as_deref(), Some("2026-04-01T00:00:00Z"));
        assert_eq!(job.ended_at.as_deref(), Some("2026-04-01T01:00:00Z"));
        assert!(job.models.is_empty() && job.usage.is_none());
        assert!(job.source_path.ends_with("2026-04-01__00-00-00"));
    }

    #[test]
    fn trial_metadata_and_roles() {
        let t = fixture();
        let traces = discover(&[&t.0]).unwrap();
        let trials: Vec<&Trace> = traces.iter().filter(|t| t.kind == "harbor-trial").collect();
        let (a, b) = (trials[0], trials[1]);
        assert_eq!(a.task_name.as_deref(), Some("hello"));
        assert_eq!(a.trial_name.as_deref(), Some("hello__AbC"));
        assert_eq!(a.agent.as_deref(), Some("codex"));
        assert_eq!(a.models, vec!["gpt-5"]);
        assert_eq!(a.parent_session_id.as_deref(), Some("job-uuid"));
        assert_eq!(a.started_at.as_deref(), Some("2026-04-01T00:00:01Z"));
        assert_eq!(a.ended_at.as_deref(), Some("2026-04-01T00:10:00Z"));
        assert!(b.models.is_empty(), "null model_info gives no model");
        let files: Vec<(&str, &str)> = a.files.iter().map(|f| (f.rel.as_str(), f.role)).collect();
        assert_eq!(
            files,
            vec![
                ("agent/codex.txt", "other"),
                ("agent/sessions/2026/04/01/rollout-x.jsonl", "other"),
                ("agent/trajectory.json", "trajectory"),
                ("artifacts/shared.txt", "artifact"),
                ("config.json", "config"),
                ("result.json", "result"),
                ("trial.log", "log"),
                ("verifier/reward.log", "log"),
                ("verifier/test-stdout.txt", "verifier"),
            ]
        );
        // The shared file appears in both trials, with identical bytes.
        let shared = |tr: &Trace| {
            let f = tr
                .files
                .iter()
                .find(|f| f.rel == "artifacts/shared.txt")
                .unwrap();
            fs::read(&f.abs).unwrap()
        };
        assert_eq!(shared(a), shared(b));
        assert_ne!(
            a.files
                .iter()
                .find(|f| f.rel == "artifacts/shared.txt")
                .unwrap()
                .abs,
            b.files
                .iter()
                .find(|f| f.rel == "artifacts/shared.txt")
                .unwrap()
                .abs
        );
        assert!(a.files.iter().all(|f| f.mtime.is_some()));
    }

    #[test]
    fn malformed_trial_result_still_a_trace() {
        let t = fixture();
        t.write(
            "jobs/2026-04-01__00-00-00/world__XyZ/result.json",
            "{not json",
        );
        let traces = discover(&[&t.0]).unwrap();
        let b = traces
            .iter()
            .filter(|t| t.kind == "harbor-trial")
            .nth(1)
            .unwrap();
        assert_eq!(b.trace_id, "harbor:jobs/2026-04-01__00-00-00/world__XyZ");
        assert_eq!(b.trial_name.as_deref(), Some("world__XyZ"));
        assert!(b.task_name.is_none() && b.agent.is_none());
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_jobs_are_not_followed() {
        let t = fixture();
        let other = TempDir::new("harbor-link");
        std::os::unix::fs::symlink(t.0.join("jobs"), other.0.join("link")).unwrap();
        assert!(discover(&[&other.0]).unwrap().is_empty());
    }
}

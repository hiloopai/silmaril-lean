//! The `trace-archive cas` / `trace-archive traces` output contract, end to end: stdout carries
//! only CIDs, stderr only `#` lines. Hermetic: the binary runs with a cleared
//! environment and a temporary HOME, on synthetic data without external
//! services or real credentials.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!("sil-cli-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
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

fn fake_token() -> String {
    format!("sk-ant-oat01-{}", "A".repeat(40))
}

fn sil_command(home: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_trace-archive"));
    command
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", home);
    command
}

fn sil(home: &Path, args: &[&str]) -> Output {
    sil_command(home).args(args).output().unwrap()
}

/// Checks the contract and returns (stdout lines, stderr lines).
fn contract(output: &Output) -> (Vec<String>, Vec<String>) {
    let stdout = String::from_utf8(output.stdout.clone()).unwrap();
    let stderr = String::from_utf8(output.stderr.clone()).unwrap();
    assert!(output.status.success(), "failed: {stderr}");
    for line in stdout.lines() {
        assert!(
            line.starts_with("bafkr4i") || line.starts_with("bafyr4i"),
            "stdout line is not a CID: {line:?}"
        );
        assert_eq!(line.len(), 59, "stdout line is not a CID: {line:?}");
    }
    for line in stderr.lines() {
        assert!(
            line.starts_with("# "),
            "stderr line is not a comment: {line:?}"
        );
    }
    (
        stdout.lines().map(str::to_owned).collect(),
        stderr.lines().map(str::to_owned).collect(),
    )
}

#[test]
fn cas_put_dry_run_scrubs_and_prints_cids() {
    let tmp = TempDir::new("put");
    let home = tmp.0.join("home");
    fs::create_dir_all(&home).unwrap();
    let token = fake_token();
    let file = tmp.write("fake.txt", &format!("auth {token}\n"));
    let out = sil(&home, &["cas", "put", "--dry-run", file.to_str().unwrap()]);
    let (stdout, stderr) = contract(&out);
    assert_eq!(stdout.len(), 1);
    assert!(stdout[0].starts_with("bafkr4i"));
    assert!(
        stderr[0].starts_with("# scrubbed 1 instances"),
        "{stderr:?}"
    );
    assert!(!String::from_utf8_lossy(&out.stderr).contains(&token));

    // The same CID as `hash` of the scrubbed text would give, and different
    // from the raw file's.
    let hashed = sil(&home, &["cas", "hash", file.to_str().unwrap()]);
    let (raw, _) = contract(&hashed);
    assert_ne!(raw, stdout);

    let quiet = sil(
        &home,
        &["cas", "put", "--dry-run", "-q", file.to_str().unwrap()],
    );
    let (q_stdout, q_stderr) = contract(&quiet);
    assert_eq!(q_stdout, stdout);
    assert!(q_stderr.is_empty());
}

#[test]
fn traces_ingest_dry_run_on_a_harbor_tree() {
    let tmp = TempDir::new("ingest");
    let home = tmp.0.join("home");
    fs::create_dir_all(&home).unwrap();
    let token = fake_token();
    tmp.write("jobs/job1/result.json", r#"{"id":"job-1"}"#);
    tmp.write("jobs/job1/config.json", "{}");
    tmp.write("jobs/job1/job.log", "job log\n");
    tmp.write(
        "jobs/job1/trial-a/result.json",
        r#"{"task_name":"t","trial_name":"trial-a"}"#,
    );
    tmp.write(
        "jobs/job1/trial-a/agent/trajectory.json",
        &format!("{{\"token\":\"{token}\"}}\n"),
    );
    let root = tmp.0.join("jobs");
    let args = [
        "traces",
        "ingest",
        "--dry-run",
        "--source",
        "harbor",
        "--harbor-root",
        root.to_str().unwrap(),
        "--machine",
        "box",
        "--author",
        "someone@example.com",
    ];
    let out = sil(&home, &args);
    let (stdout, stderr) = contract(&out);
    assert_eq!(stdout.len(), 2, "{stderr:?}");
    assert!(stdout.iter().all(|l| l.starts_with("bafyr4i")));
    assert!(stderr[0].starts_with("# dry-run harbor-job harbor:job1: 3 files"));
    assert!(stderr[1].starts_with("# dry-run harbor-trial harbor:job1/trial-a: 2 files"));
    assert!(stderr[1].contains("scrubbed 1 instances"));
    assert!(
        stderr
            .last()
            .unwrap()
            .starts_with("# dry-run total: 2 traces")
    );
    assert!(!String::from_utf8_lossy(&out.stderr).contains(&token));
    // No catalogue was created.
    assert!(!home.join(".local/share/silmaril").exists());

    // Deterministic: the same tree gives the same CIDs.
    let (again, _) = contract(&sil(&home, &args));
    assert_eq!(again, stdout);
}

#[test]
fn traces_ingest_rejects_invalid_utf8_policy_before_catalogue_write() {
    let tmp = TempDir::new("ingest-policy");
    let jobs = tmp.0.join("jobs");
    fs::create_dir(&jobs).unwrap();
    let db = tmp.0.join("traces.sqlite");
    let policy = tmp.0.join("private-policy-name.env");
    let secret = "synthetic-policy-value";
    let mut contents = format!("TOKEN={secret}\n").into_bytes();
    contents.push(0xff);
    fs::write(&policy, contents).unwrap();

    let out = sil_command(&tmp.0)
        .env("SILMARIL_CAS_ENDPOINT", "http://127.0.0.1:1")
        .env("SILMARIL_CAS_KEY", "test-id:test-secret")
        .args(["traces", "ingest", "--no-publish", "--source", "harbor"])
        .arg("--harbor-root")
        .arg(&jobs)
        .arg("--secrets-file")
        .arg(&policy)
        .arg("--db")
        .arg(&db)
        .output()
        .unwrap();

    assert!(!db.exists(), "invalid policy allowed a catalogue write");
    assert!(!out.status.success(), "invalid policy was accepted");
    assert!(out.stdout.is_empty());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("could not read --secrets-file #1"),
        "{stderr}"
    );
    assert!(stderr.contains("valid UTF-8"), "{stderr}");
    assert!(!stderr.contains(secret));
    assert!(!stderr.contains("private-policy-name.env"));
}

#[test]
fn hash_works_but_legacy_download_requires_endpoint() {
    let tmp = TempDir::new("endpoint");
    let path = tmp.write("input", "synthetic object");
    let (cids, _) = contract(&sil(&tmp.0, &["cas", "hash", path.to_str().unwrap()]));
    assert_eq!(cids.len(), 1);

    let out = sil(&tmp.0, &["cas", "get", &cids[0]]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("set SILMARIL_CAS_ENDPOINT"));
}

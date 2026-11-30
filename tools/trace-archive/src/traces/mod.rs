//! `trace-archive traces`: archive agent transcripts (Claude Code sessions with their
//! subagents and workflows, Codex rollouts, Harbor trials) into the CAS.
//!
//! Each trace becomes a `vc.cov.traces.snapshot` BDASL record (see
//! `lexicons/vc/cov/traces/`) linking to one raw blob per scrubbed file. The
//! record is uploaded as a dag-cbor object; its CID is the snapshot's handle.
//! A SQLite catalogue (`~/.local/share/silmaril/traces.sqlite`, honouring
//! `XDG_DATA_HOME`, overridable with `--db`) maps metadata to CIDs.
//!
//! Output contract, as for `trace-archive cas`: stdout carries one snapshot CID per
//! ingested trace (only for snapshots that are new or changed, unless
//! `--all-cids`); stderr carries only `#` comment lines.

mod archive;
pub mod catalog;
pub mod claude;
pub mod codex;
pub mod harbor;
pub mod snapshot;
pub mod validate;

use crate::cas::cid::{Cid, Codec};
use crate::cas::dagcbor::{self, Value};
use crate::cas::{self, scrub, store};
use catalog::Catalog;
use clap::{Args as ClapArgs, Subcommand, ValueEnum};
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};
use snapshot::{Entry, ScrubTotals, Trace};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[derive(ClapArgs)]
pub struct Args {
    #[command(subcommand)]
    command: Command,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Source {
    Claude,
    Codex,
    Harbor,
    All,
}

#[derive(Subcommand)]
enum Command {
    /// Append, compact, or rebuild a named trace archive
    Archive(archive::Args),
    /// Snapshot traces into the CAS and record them in the catalogue
    Ingest(IngestArgs),
    /// Upload the catalogue database itself and print its CID
    Snapshot(DbArgs),
    /// Push this machine's changed traces to the shared index
    /// (`traces/index.db` in the bucket) with an optimistic, ETag-conditional
    /// update
    Publish(PublishArgs),
    /// Print index statistics and the most recent traces
    Stats(StatsArgs),
    /// Run a read-only SQL query against the index and print TSV
    Query(QueryArgs),
    /// Check the shared index and the BDASL records and blobs it points to
    Validate(ValidateArgs),
    /// Rebuild the index's file rows from the snapshot records in the CAS
    Reindex(ReindexArgs),
    /// Remove traces from the local catalogue and the shared index
    Forget(ForgetArgs),
    /// Print a snapshot record as DAG-JSON
    Show(ShowArgs),
    /// Rebuild a snapshot's directory tree from the CAS
    Export(ExportArgs),
}

#[derive(ClapArgs)]
pub struct IngestArgs {
    #[arg(long, value_enum, default_value = "all")]
    pub source: Source,
    /// Machine name recorded in snapshots (default: the hostname)
    #[arg(long)]
    pub machine: Option<String>,
    /// Author recorded in snapshots (default: `git config --global user.email`)
    #[arg(long)]
    pub author: Option<String>,
    /// Root for Claude Code projects (default ~/.claude/projects)
    #[arg(long)]
    pub claude_root: Option<PathBuf>,
    /// Root for Codex sessions (default ~/.codex/sessions)
    #[arg(long)]
    pub codex_root: Option<PathBuf>,
    /// Harbor jobs directories to walk (any directory containing job dirs
    /// with `result.json`; none by default)
    #[arg(long)]
    pub harbor_root: Vec<PathBuf>,
    /// Only these trace paths: a Claude `<session>.jsonl` (its sibling
    /// directory comes with it), a Codex rollout, or a Harbor trial/job dir
    #[arg(long)]
    pub only: Vec<PathBuf>,
    /// Skip traces modified within this many minutes (still being written)
    #[arg(long, default_value_t = 0)]
    pub settle_minutes: u64,
    /// Scrub, hash and report, but upload nothing and leave the catalogue alone
    #[arg(long)]
    pub dry_run: bool,
    #[arg(long)]
    pub secrets_file: Vec<PathBuf>,
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Don't merge the catalogue into the shared index after ingesting
    #[arg(long)]
    pub no_publish: bool,
    /// Re-read, scrub and hash every file (and HEAD every blob) instead of
    /// skipping files whose mtime and size match the catalogue
    #[arg(long)]
    pub strict: bool,
    /// Parallel blob uploads
    #[arg(long, default_value_t = 16)]
    pub jobs: usize,
    /// Print every snapshot CID, not only new ones
    #[arg(long)]
    pub all_cids: bool,
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct DbArgs {
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Additional credential files whose values should be scrubbed.
    #[arg(long)]
    pub secrets_file: Vec<PathBuf>,
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct PublishArgs {
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Additional credential files whose values should be scrubbed.
    #[arg(long)]
    pub secrets_file: Vec<PathBuf>,
    /// Object key of the shared index
    #[arg(long, default_value = INDEX_KEY)]
    pub key: String,
    /// Attempts before giving up when the index keeps changing underneath
    #[arg(long, default_value_t = 5)]
    pub max_attempts: u32,
    /// Re-check every local trace against the index, not only those changed
    /// since they were last published
    #[arg(long)]
    pub all: bool,
    #[arg(long, short)]
    pub quiet: bool,
}

/// Where the shared index of all traces lives in the bucket.
pub const INDEX_KEY: &str = "traces/index.db";

/// Which index to read: the shared one in the bucket, or a local catalogue.
#[derive(ClapArgs)]
pub struct IndexSource {
    /// Read this local catalogue instead of the shared index
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Object key of the shared index
    #[arg(long, default_value = INDEX_KEY)]
    pub key: String,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum RecentBy {
    Started,
    Updated,
    Ended,
}

#[derive(ClapArgs)]
pub struct StatsArgs {
    #[command(flatten)]
    pub index: IndexSource,
    /// How many of the most recent traces to list (0 for none)
    #[arg(long, short = 'n', default_value_t = 5)]
    pub recent: usize,
    /// Which time "recent" means: when the trace was last updated in the
    /// index, or when the session started or ended
    #[arg(long, value_enum, default_value = "updated")]
    pub by: RecentBy,
    /// Only list traces of this kind (e.g. claude-session, harbor-trial)
    #[arg(long)]
    pub kind: Option<String>,
}

#[derive(ClapArgs)]
pub struct QueryArgs {
    #[command(flatten)]
    pub index: IndexSource,
    /// One read-only SQL statement over `traces` and `files`, e.g.
    /// "SELECT kind, COUNT(*), SUM(output_tokens) FROM traces GROUP BY kind"
    pub sql: String,
    /// Omit the header line
    #[arg(long)]
    pub no_header: bool,
}

#[derive(ClapArgs)]
pub struct ValidateArgs {
    /// Validate this local catalogue instead of the shared index
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Object key of the shared index
    #[arg(long, default_value = INDEX_KEY)]
    pub key: String,
    /// Check a random sample of N records (default: all)
    #[arg(long, value_name = "N")]
    pub sample: Option<usize>,
    /// Seed for --sample (default: from the clock; printed for reruns)
    #[arg(long)]
    pub seed: Option<u64>,
    /// Download and re-hash linked blobs instead of only checking they exist
    #[arg(long)]
    pub deep: bool,
    /// Only check the index itself and print its stats
    #[arg(long)]
    pub index_only: bool,
    /// Parallel requests for blob checks
    #[arg(long, default_value_t = 16)]
    pub jobs: usize,
    /// Don't print a line per valid record
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct ReindexArgs {
    /// Reindex this local catalogue in place instead of the shared index
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Additional credential files whose values should be scrubbed.
    #[arg(long)]
    pub secrets_file: Vec<PathBuf>,
    /// Object key of the shared index
    #[arg(long, default_value = INDEX_KEY)]
    pub key: String,
    #[arg(long, default_value_t = 5)]
    pub max_attempts: u32,
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct ForgetArgs {
    /// Trace ids to forget
    pub trace_ids: Vec<String>,
    /// Also forget every trace whose source path starts with this prefix
    #[arg(long)]
    pub source_prefix: Option<String>,
    /// Local catalogue (default ~/.local/share/silmaril/traces.sqlite)
    #[arg(long)]
    pub db: Option<PathBuf>,
    /// Additional credential files whose values should be scrubbed.
    #[arg(long)]
    pub secrets_file: Vec<PathBuf>,
    /// Object key of the shared index
    #[arg(long, default_value = INDEX_KEY)]
    pub key: String,
    /// Only the local catalogue
    #[arg(long)]
    pub local_only: bool,
    /// Show what would be forgotten, change nothing
    #[arg(long)]
    pub dry_run: bool,
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct ShowArgs {
    pub cid: String,
}

#[derive(ClapArgs)]
pub struct ExportArgs {
    pub cid: String,
    /// Destination directory (created; must be empty or absent)
    #[arg(long, short)]
    pub output: PathBuf,
}

pub fn run(args: Args) -> Result<()> {
    match args.command {
        Command::Archive(a) => archive::run(a),
        Command::Ingest(a) => ingest(&a),
        Command::Snapshot(a) => snapshot_db(&a),
        Command::Publish(a) => {
            let db = db_path(&a.db)?;
            if !db.is_file() {
                bail!("no catalogue at {}", db.display());
            }
            let config = store::Config::load()?;
            let scrubber = cas::build_scrubber(&a.secrets_file, &config)?;
            let client = store::Client::new(config)?;
            publish_index(
                &client,
                &scrubber,
                &db,
                &a.key,
                a.max_attempts,
                a.all,
                a.quiet,
            )
        }
        Command::Stats(a) => stats_cmd(&a),
        Command::Query(a) => query_cmd(&a),
        Command::Validate(a) => validate_cmd(&a),
        Command::Reindex(a) => reindex_cmd(&a),
        Command::Forget(a) => forget_cmd(&a),
        Command::Show(a) => show(&a),
        Command::Export(a) => export(&a),
    }
}

/// Where objects go: the R2 client, or an in-memory map in tests.
trait Store: Sync {
    fn exists(&self, cid: &Cid) -> Result<bool>;
    fn put(&self, cid: &Cid, bytes: &[u8]) -> Result<()>;
}

impl Store for store::Client {
    fn exists(&self, cid: &Cid) -> Result<bool> {
        store::Client::exists(self, cid)
    }
    fn put(&self, cid: &Cid, bytes: &[u8]) -> Result<()> {
        store::Client::put(self, cid, bytes)
    }
}

/// Writes a `#` comment line unless `quiet`. Comment output is best effort.
fn comment(err: &mut dyn Write, quiet: bool, line: std::fmt::Arguments<'_>) {
    if !quiet {
        let _ = writeln!(err, "# {line}");
    }
}

/// Adds `other` into `into`, kind by kind. Unique counts are summed, so a
/// secret seen in several files counts once per file.
fn merge_report(into: &mut scrub::Report, other: &scrub::Report) {
    into.instances += other.instances;
    into.unique += other.unique;
    for (kind, (instances, unique)) in &other.by_kind {
        let slot = into.by_kind.entry(kind.clone()).or_default();
        slot.0 += instances;
        slot.1 += unique;
    }
}

/// `{files, verified, mismatched, missing}` for a harness manifest against
/// the files actually found (raw SHA-256 and, when the manifest has it,
/// size).
fn manifest_check(
    manifest: &[snapshot::ManifestEntry],
    observed: &HashMap<&str, (String, u64)>,
) -> Value {
    let (mut verified, mut mismatched, mut missing) = (0i64, 0i64, 0i64);
    for m in manifest {
        match observed.get(m.rel.as_str()) {
            None => missing += 1,
            Some((hash, bytes)) if *hash == m.sha256 && m.bytes.is_none_or(|b| b == *bytes) => {
                verified += 1
            }
            Some(_) => mismatched += 1,
        }
    }
    let mut map = BTreeMap::new();
    map.insert("files".to_owned(), Value::Int(manifest.len() as i64));
    map.insert("verified".to_owned(), Value::Int(verified));
    map.insert("mismatched".to_owned(), Value::Int(mismatched));
    map.insert("missing".to_owned(), Value::Int(missing));
    Value::Map(map)
}

/// Producer fields that advertise a digest of trace input before scrubbing.
const ORIGINAL_SOURCE_DIGEST_FIELDS: [&str; 4] = [
    "source_sha256",
    "sourceSha256",
    "trace_manifest_sha256",
    "traceManifestSha256",
];

fn is_original_source_digest(field: &str) -> bool {
    ORIGINAL_SOURCE_DIGEST_FIELDS.contains(&field)
}

/// Harbor's manifests carry hashes of the original trace files. Verification
/// compares them in memory; the archived JSON keeps the other manifest fields.
fn strip_harbor_source_digests(path: &str, bytes: Vec<u8>) -> Result<Vec<u8>> {
    use serde_json::Value as Json;

    fn remove(value: &mut Json, manifest: bool) -> bool {
        match value {
            Json::Object(fields) => {
                let before = fields.len();
                fields.retain(|key, _| {
                    !is_original_source_digest(key) && !(manifest && key == "sha256")
                });
                let mut changed = fields.len() != before;
                for value in fields.values_mut() {
                    changed |= remove(value, manifest);
                }
                changed
            }
            Json::Array(values) => {
                let mut changed = false;
                for value in values {
                    changed |= remove(value, manifest);
                }
                changed
            }
            _ => false,
        }
    }

    let contains_digest_field = |bytes: &[u8]| {
        ORIGINAL_SOURCE_DIGEST_FIELDS.iter().any(|field| {
            bytes
                .windows(field.len())
                .any(|window| window == field.as_bytes())
        })
    };
    if path.ends_with(".json") {
        let manifest = path.rsplit('/').next() == Some("trace-manifest.json");
        match serde_json::from_slice::<Json>(&bytes) {
            Ok(mut value) => {
                if remove(&mut value, manifest) {
                    return Ok(value.to_string().into_bytes());
                }
            }
            Err(_) if manifest || contains_digest_field(&bytes) => {
                bail!("invalid Harbor provenance JSON; refusing to upload it");
            }
            Err(_) => {}
        }
    } else if path.ends_with(".jsonl") {
        let mut out = Vec::new();
        for line in bytes.split_inclusive(|byte| *byte == b'\n') {
            match serde_json::from_slice::<Json>(line) {
                Ok(mut value) => {
                    if remove(&mut value, false) {
                        out.extend(value.to_string().bytes());
                        if line.ends_with(b"\n") {
                            out.push(b'\n');
                        }
                    } else {
                        out.extend_from_slice(line);
                    }
                }
                Err(_) if contains_digest_field(line) => {
                    bail!("invalid Harbor provenance JSONL; refusing to upload it");
                }
                Err(_) => out.extend_from_slice(line),
            }
        }
        return Ok(out);
    }
    Ok(bytes)
}

/// Upload batches flush once this many scrubbed bytes are pending.
const PENDING_LIMIT: usize = 256 << 20;

/// What happened to one trace.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
    New(Cid),
    Unchanged(Cid),
    Skipped,
}

#[derive(Default)]
struct Totals {
    traces: usize,
    new: usize,
    unchanged: usize,
    skipped: usize,
    files: usize,
    /// Files taken from the catalogue because mtime and size were unchanged.
    reused: usize,
    bytes: u64,
    new_blobs: usize,
    report: scrub::Report,
    by_trace_kind: BTreeMap<&'static str, usize>,
}

/// The per-run state of `ingest`. `store == None` is a dry run; the
/// catalogue is then read-only (or absent) and never written.
struct Ingest<'a> {
    scrubber: &'a scrub::Scrubber,
    store: Option<&'a dyn Store>,
    catalog: Option<Catalog>,
    machine: String,
    author: String,
    all_cids: bool,
    quiet: bool,
    /// Blobs already handled in this run (uploaded, or found present).
    seen_blobs: HashSet<Cid>,
    /// Re-read every file instead of trusting unchanged mtime and size.
    strict: bool,
    /// Parallel HEAD/PUT requests for blobs.
    jobs: usize,
    totals: Totals,
}

impl Ingest<'_> {
    fn dry_run(&self) -> bool {
        self.store.is_none()
    }

    fn prefix(&self) -> &'static str {
        if self.dry_run() { "dry-run " } else { "" }
    }

    /// HEADs and uploads blobs with `self.jobs` parallel requests; returns how
    /// many were new to the store. The first failure is returned (after the
    /// other requests in flight finish).
    fn upload(&self, pending: Vec<(Cid, Vec<u8>)>) -> Result<usize> {
        let Some(store) = self.store else {
            return Ok(0);
        };
        let next = std::sync::atomic::AtomicUsize::new(0);
        let fresh = std::sync::atomic::AtomicUsize::new(0);
        let failure = std::sync::Mutex::new(None);
        std::thread::scope(|scope| {
            for _ in 0..self.jobs.clamp(1, pending.len().max(1)) {
                scope.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((cid, bytes)) = pending.get(i) else {
                            break;
                        };
                        if failure.lock().unwrap().is_some() {
                            break;
                        }
                        let result = store.exists(cid).and_then(|exists| {
                            if exists {
                                Ok(false)
                            } else {
                                store
                                    .put(cid, bytes)
                                    .wrap_err_with(|| format!("could not upload {cid}"))
                                    .map(|()| true)
                            }
                        });
                        match result {
                            Ok(true) => {
                                fresh.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            }
                            Ok(false) => {}
                            Err(e) => {
                                failure.lock().unwrap().get_or_insert(e);
                            }
                        }
                    }
                });
            }
        });
        match failure.into_inner().unwrap() {
            Some(e) => Err(e),
            None => Ok(fresh.into_inner()),
        }
    }

    /// Whether this blob was already handled in this run. Catalogued blobs
    /// are still checked with a HEAD, so a catalogue reused against another
    /// bucket, or a bucket that lost objects, cannot silently miss uploads.
    fn blob_known(&self, cid: &Cid) -> Result<bool> {
        Ok(self.seen_blobs.contains(cid))
    }

    /// Check identities and paths before diagnostics can display them. Some
    /// catalogue fields, such as source_path, are absent from the CAS record.
    fn check_identity(&self, trace: &Trace) -> Result<()> {
        let contains_secret = |text: &str| self.scrubber.scan(text.as_bytes()).instances > 0;
        if contains_secret(&trace.trace_id)
            || contains_secret(&trace.source_path.to_string_lossy())
            || trace.files.iter().any(|file| {
                contains_secret(&file.rel) || contains_secret(&file.abs.to_string_lossy())
            })
            || trace.started_at.as_deref().is_some_and(contains_secret)
            || trace.ended_at.as_deref().is_some_and(contains_secret)
        {
            bail!("trace metadata contains secrets; refusing to upload it");
        }
        Ok(())
    }

    /// Scrubs, hashes and (unless dry) uploads one trace, then builds, checks,
    /// uploads and catalogues its record. Reads each file exactly once.
    fn trace(
        &mut self,
        trace: &Trace,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> Result<Outcome> {
        self.check_identity(trace)?;
        let prefix = self.prefix();
        let quiet = self.quiet;
        self.totals.traces += 1;
        *self.totals.by_trace_kind.entry(trace.kind).or_default() += 1;

        let mut entries = Vec::with_capacity(trace.files.len());
        let mut sources = Vec::with_capacity(trace.files.len());
        let mut report = scrub::Report::default();
        let mut new_blobs = 0;
        let mut reused = 0;
        // Blobs to HEAD and upload, in parallel, in batches.
        let mut pending: Vec<(Cid, Vec<u8>)> = Vec::new();
        let mut pending_bytes = 0usize;
        // Files whose mtime and on-disk size match the catalogue are taken
        // from it without reading (unless --strict).
        let cache = match (&self.catalog, self.strict) {
            (Some(cat), false) => cat.file_cache(&trace.trace_id)?,
            _ => Default::default(),
        };
        let manifest_paths: HashSet<&str> = trace.manifest.iter().map(|m| m.rel.as_str()).collect();
        let mut observed = HashMap::new();
        for file in &trace.files {
            let verify_manifest = manifest_paths.contains(file.rel.as_str());
            if !verify_manifest
                && let Some(cached) = cache.get(&file.rel)
                && cached.mtime.is_some()
                && cached.mtime == file.mtime
                && let Some(source) = &cached.source
                && fs::symlink_metadata(&file.abs).is_ok_and(|m| m.len() == source.bytes)
                && let Some(file_report) = catalog::parse_scrub(&source.scrub)
            {
                merge_report(&mut report, &file_report);
                self.seen_blobs.insert(cached.cid);
                entries.push(Entry {
                    rel: file.rel.clone(),
                    role: file.role,
                    mtime: file.mtime.clone(),
                    blob: cached.cid,
                    size: cached.bytes,
                });
                sources.push(source.clone());
                reused += 1;
                continue;
            }
            let data = match fs::read(&file.abs) {
                Ok(data) => data,
                Err(e) => {
                    comment(
                        err,
                        quiet,
                        format_args!(
                            "{prefix}skipped {} {}: could not read {}: {e}",
                            trace.kind,
                            trace.trace_id,
                            file.abs.display()
                        ),
                    );
                    self.totals.skipped += 1;
                    return Ok(Outcome::Skipped);
                }
            };
            if verify_manifest {
                use sha2::Digest;
                let digest = data_encoding::HEXLOWER.encode(&sha2::Sha256::digest(&data));
                observed.insert(file.rel.as_str(), (digest, data.len() as u64));
            }
            let (mut scrubbed, file_report) = self.scrubber.scrub(&data);
            sources.push(catalog::FileSource {
                bytes: data.len() as u64,
                scrub: catalog::format_scrub(&file_report),
            });
            drop(data);
            if trace.harness == "harbor" {
                scrubbed = strip_harbor_source_digests(&file.rel, scrubbed)?;
            }
            if self.scrubber.scan(&scrubbed).instances > 0 {
                bail!("the trace file contains restricted data after scrubbing");
            }
            let cid = Cid::of(&scrubbed);
            let size = scrubbed.len() as u64;
            if !self.blob_known(&cid)? {
                self.seen_blobs.insert(cid);
                if self.store.is_some() {
                    pending_bytes += scrubbed.len();
                    pending.push((cid, scrubbed));
                    if pending_bytes > PENDING_LIMIT {
                        new_blobs += self.upload(std::mem::take(&mut pending))?;
                        pending_bytes = 0;
                    }
                } else {
                    new_blobs += 1;
                }
            }
            merge_report(&mut report, &file_report);
            entries.push(Entry {
                rel: file.rel.clone(),
                role: file.role,
                mtime: file.mtime.clone(),
                blob: cid,
                size,
            });
        }
        new_blobs += self.upload(pending)?;
        // Check the harness's own manifest against the raw bytes.
        let checked;
        let trace: &Trace = if trace.manifest.is_empty() {
            trace
        } else {
            let mut t = trace.clone();
            t.meta.insert(
                "manifest".to_owned(),
                manifest_check(&t.manifest, &observed),
            );
            checked = t;
            &checked
        };
        let bytes: u64 = entries.iter().map(|e| e.size).sum();
        let totals = ScrubTotals {
            instances: report.instances as u64,
            unique: report.unique as u64,
            kinds: report.by_kind.keys().cloned().collect(),
        };
        let created_at = created_at(trace, &entries);
        let build = |prev: Option<Cid>| -> Result<_> {
            let record = dagcbor::encode(&snapshot::record(
                trace,
                &self.machine,
                &self.author,
                &entries,
                &totals,
                prev,
                &created_at,
            ));
            let found = self.scrubber.scan(&record);
            if found.instances > 0 {
                bail!(
                    "the snapshot record contains secrets ({}); refusing to upload it",
                    found.summary()
                );
            }
            Ok((Cid::with_codec(Codec::DagCbor, &record), record))
        };

        // Unchanged if rebuilding the latest snapshot in its own position
        // (with its own `prev`) reproduces it, or the new record exists.
        let latest = match &self.catalog {
            Some(cat) => cat.latest(&trace.trace_id)?,
            None => None,
        };
        let mut unchanged = None;
        if let (Some(cat), Some(latest)) = (&self.catalog, latest) {
            let prev = cat.prev_of(&latest)?.flatten();
            if build(prev)?.0 == latest {
                unchanged = Some(latest);
            }
        }
        let (cid, record_bytes) = build(latest)?;
        // Already this trace's head. (Matching the CID alone is not enough:
        // two traces with identical contents, e.g. a copied Harbor job, share
        // a record, and each must still be catalogued under its own id.)
        if unchanged.is_none() && latest == Some(cid) {
            unchanged = Some(cid);
        }

        self.totals.files += entries.len();
        self.totals.reused += reused;
        self.totals.bytes += bytes;
        self.totals.new_blobs += new_blobs;
        merge_report(&mut self.totals.report, &report);

        if let Some(cid) = unchanged {
            comment(
                err,
                quiet,
                format_args!(
                    "{prefix}unchanged {} {} -> {cid}",
                    trace.kind, trace.trace_id
                ),
            );
            if self.all_cids {
                writeln!(out, "{cid}").into_diagnostic()?;
            }
            // Files read this time (not taken from the cache) now have known
            // source sizes and scrub counts: save them so the next run can
            // skip them.
            if self.store.is_some()
                && reused < entries.len()
                && let Some(cat) = &mut self.catalog
            {
                cat.update_sources(&trace.trace_id, &entries, &sources)?;
            }
            self.totals.unchanged += 1;
            return Ok(Outcome::Unchanged(cid));
        }

        if let Some(store) = self.store {
            if !store.exists(&cid)? {
                store.put(&cid, &record_bytes).wrap_err_with(|| {
                    format!("could not upload the record for {}", trace.trace_id)
                })?;
            }
            if let Some(cat) = &mut self.catalog {
                cat.record(
                    &cid,
                    trace,
                    &self.machine,
                    &self.author,
                    &entries,
                    &sources,
                    &totals,
                    latest.as_ref(),
                    &snapshot::now_rfc3339(),
                )?;
            }
        }
        comment(
            err,
            quiet,
            format_args!(
                "{prefix}{} {}: {} files ({}), {reused} unchanged by mtime, {new_blobs} new blobs, \
                 scrubbed {} -> {cid}",
                trace.kind,
                trace.trace_id,
                entries.len(),
                cas::human_size(bytes),
                report.summary()
            ),
        );
        writeln!(out, "{cid}").into_diagnostic()?;
        out.flush().into_diagnostic()?;
        self.totals.new += 1;
        Ok(Outcome::New(cid))
    }

    fn total_line(&self, err: &mut dyn Write) {
        let t = &self.totals;
        let kinds: Vec<String> = t
            .by_trace_kind
            .iter()
            .map(|(kind, n)| format!("{kind}:{n}"))
            .collect();
        let kinds = if kinds.is_empty() {
            String::new()
        } else {
            format!(" [{}]", kinds.join(", "))
        };
        comment(
            err,
            self.quiet,
            format_args!(
                "{}total: {} traces{kinds} ({} new, {} unchanged, {} skipped), {} files ({}), \
                 {} unchanged by mtime, {} new blobs, scrubbed {}",
                self.prefix(),
                t.traces,
                t.new,
                t.unchanged,
                t.skipped,
                t.files,
                cas::human_size(t.bytes),
                t.reused,
                t.new_blobs,
                t.report.summary()
            ),
        );
    }
}

/// The record's `createdAt`: the newest file mtime, else the trace's end
/// time (when it is a lexicon datetime), else now. Derived from the content
/// rather than the clock, so re-ingesting an unchanged trace reproduces the
/// same record CID.
fn created_at(trace: &Trace, entries: &[Entry]) -> String {
    entries
        .iter()
        .filter_map(|e| e.mtime.clone())
        .max()
        .or_else(|| trace.ended_at.clone().filter(|t| snapshot::is_datetime(t)))
        .unwrap_or_else(snapshot::now_rfc3339)
}

fn home() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .filter(|h| !h.is_empty())
        .map(PathBuf::from)
}

/// `HOSTNAME`, else `hostname -s`, else empty (omitted from records).
fn hostname() -> String {
    if let Ok(h) = std::env::var("HOSTNAME")
        && !h.trim().is_empty()
    {
        return h.trim().to_owned();
    }
    std::process::Command::new("hostname")
        .arg("-s")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .unwrap_or_default()
}

/// `git config --global user.email` (not repo-local, so the author does not
/// depend on the directory ingest runs from), else `unknown`.
fn git_email() -> String {
    std::process::Command::new("git")
        .args(["config", "--global", "user.email"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .filter(|e| !e.is_empty())
        .unwrap_or_else(|| "unknown".to_owned())
}

fn source_of(kind: &str) -> Source {
    match kind {
        "claude-session" => Source::Claude,
        "codex-session" => Source::Codex,
        _ => Source::Harbor,
    }
}

fn source_name(source: Source) -> &'static str {
    match source {
        Source::Claude => "claude",
        Source::Codex => "codex",
        Source::Harbor => "harbor",
        Source::All => "all",
    }
}

/// The trace an `--only` path names.
fn only_trace(path: &Path, harbor_roots: &[PathBuf]) -> Result<Trace> {
    let name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    if path.is_file() && name.ends_with(".jsonl") {
        return if name.starts_with("rollout-") {
            codex::rollout(path)
        } else {
            claude::session(path)
        };
    }
    if path.exists() {
        let want = fs::canonicalize(path).into_diagnostic()?;
        // Under a --harbor-root, discover from that root, so the trace gets
        // the same id as a full ingest gives it. Otherwise from the parent (a
        // job is found from its parent; a trial from its job).
        let given_root = harbor_roots
            .iter()
            .filter_map(|r| fs::canonicalize(r).ok())
            .find(|r| want.starts_with(r) && *r != want);
        // A loose file is a trace only directly under a given Harbor root.
        if !want.is_dir() && given_root.as_deref() != want.parent() {
            bail!(
                "--only {}: a single file is a Harbor trace only directly under a --harbor-root",
                path.display()
            );
        }
        let root = given_root.unwrap_or_else(|| want.parent().unwrap_or(&want).to_path_buf());
        // The most specific kind wins: a trial or job directory is also an
        // experiment-like directory when seen from its parent.
        let rank = |kind: &str| match kind {
            "harbor-trial" => 0,
            "harbor-job" => 1,
            "harbor-run" => 2,
            _ => 3,
        };
        if let Some(trace) = harbor::discover(&[&root])?
            .into_iter()
            .filter(|t| fs::canonicalize(&t.source_path).is_ok_and(|p| p == want))
            .min_by_key(|t| rank(t.kind))
        {
            return Ok(trace);
        }
    }
    bail!(
        "--only {}: not a Claude session (.jsonl), a Codex rollout, or a Harbor experiment, run, job or trial",
        path.display()
    );
}

/// Keep discovery diagnostics from printing source paths or metadata that
/// the scrubber would refuse during ingestion.
fn safe_discovery(args: &IngestArgs, scrubber: &scrub::Scrubber) -> Result<Vec<Trace>> {
    discover(args).map_err(|error| {
        if error
            .chain()
            .any(|cause| scrubber.scan(cause.to_string().as_bytes()).instances > 0)
        {
            miette!("could not discover traces: diagnostic contained restricted metadata")
        } else {
            error
        }
    })
}

/// The traces selected by `--source`, `--only` and the roots.
fn discover(args: &IngestArgs) -> Result<Vec<Trace>> {
    let wants = |s: Source| args.source == Source::All || args.source == s;
    if !args.only.is_empty() {
        let mut out = Vec::new();
        for path in &args.only {
            let trace = only_trace(path, &args.harbor_root)?;
            let source = source_of(trace.kind);
            if !wants(source) {
                bail!(
                    "--only {} is a {} trace, but --source is {}",
                    path.display(),
                    source_name(source),
                    source_name(args.source)
                );
            }
            out.push(trace);
        }
        return Ok(out);
    }
    let home = home();
    let root = |given: &Option<PathBuf>, rel: &str| -> Result<PathBuf> {
        given
            .clone()
            .or_else(|| home.as_ref().map(|h| h.join(rel)))
            .ok_or_else(|| miette!("HOME is not set; pass the root explicitly"))
    };
    let mut out = Vec::new();
    if wants(Source::Claude) {
        out.extend(claude::discover(&root(
            &args.claude_root,
            ".claude/projects",
        )?)?);
    }
    if wants(Source::Codex) {
        out.extend(codex::discover(&root(
            &args.codex_root,
            ".codex/sessions",
        )?)?);
    }
    if wants(Source::Harbor) && !args.harbor_root.is_empty() {
        let roots: Vec<&Path> = args.harbor_root.iter().map(PathBuf::as_path).collect();
        out.extend(harbor::discover(&roots)?);
    }
    Ok(out)
}

/// Seconds since the newest file of `trace` was modified, if any is newer
/// than `settle`.
fn still_settling(trace: &Trace, settle: Duration) -> Option<u64> {
    let now = SystemTime::now();
    trace
        .files
        .iter()
        .filter_map(|f| fs::metadata(&f.abs).and_then(|m| m.modified()).ok())
        .map(|m| now.duration_since(m).unwrap_or_default())
        .filter(|age| *age < settle)
        .min()
        .map(|age| age.as_secs())
}

fn db_path(given: &Option<PathBuf>) -> Result<PathBuf> {
    given
        .clone()
        .or_else(catalog::default_path)
        .ok_or_else(|| miette!("cannot locate the catalogue (HOME is not set); pass --db"))
}

/// Discovers traces from the selected sources, and for each: reads every
/// file, scrubs and puts it, builds the
/// snapshot record with summed scrub counts and per-file roles, links `prev`
/// to the latest catalogued snapshot of the same trace when that differs,
/// puts the record, and records it in the catalogue. A trace whose record
/// CID is already catalogued is reported as `# unchanged …` and does nothing
/// else (idempotent). Per trace, stderr gets one line:
/// `# <kind> <id>: <n> files (<size>), <k> new blobs, scrubbed <summary> -> <cid>`.
/// At the end, a total line including scrub counts by kind across all traces.
/// With `--dry-run`, the same lines prefixed `# dry-run`.
fn ingest(args: &IngestArgs) -> Result<()> {
    let config = store::Config::load_for_scrub();
    let scrubber = cas::build_scrubber(&args.secrets_file, &config)?;
    let client = if args.dry_run {
        None
    } else {
        Some(store::Client::new(config)?)
    };
    let db = db_path(&args.db)?;
    let catalog = if args.dry_run {
        db.exists()
            .then(|| Catalog::open_read_only(&db))
            .transpose()?
    } else {
        Some(Catalog::open(&db)?)
    };
    let traces = safe_discovery(args, &scrubber)?;
    let mut run = Ingest {
        scrubber: &scrubber,
        store: client.as_ref().map(|c| c as &dyn Store),
        catalog,
        machine: args.machine.clone().unwrap_or_else(hostname),
        author: args.author.clone().unwrap_or_else(git_email),
        all_cids: args.all_cids,
        quiet: args.quiet,
        seen_blobs: HashSet::new(),
        strict: args.strict,
        jobs: args.jobs,
        totals: Totals::default(),
    };
    let settle = Duration::from_secs(args.settle_minutes.saturating_mul(60));
    let mut out = io::stdout().lock();
    let mut err = io::stderr().lock();
    for trace in &traces {
        run.check_identity(trace)?;
        if !settle.is_zero()
            && let Some(age) = still_settling(trace, settle)
        {
            run.totals.traces += 1;
            run.totals.skipped += 1;
            comment(
                &mut err,
                args.quiet,
                format_args!(
                    "{}settling {} {}: modified {age}s ago",
                    run.prefix(),
                    trace.kind,
                    trace.trace_id
                ),
            );
            continue;
        }
        run.trace(trace, &mut out, &mut err)
            .wrap_err_with(|| format!("ingesting {} {}", trace.kind, trace.trace_id))?;
    }
    out.flush().into_diagnostic()?;
    run.total_line(&mut err);
    drop(err);
    // One index update per run, after every blob and record is uploaded.
    match &client {
        Some(client) if !args.no_publish => {
            drop(run);
            publish_index(client, &scrubber, &db, INDEX_KEY, 5, false, args.quiet)
        }
        _ => Ok(()),
    }
}

/// Optimistic update of the shared index: GET it with its ETag (or start
/// empty if it does not exist), apply this machine's changed traces to the
/// copy ([`Catalog::publish_into`]: only traces whose head moved since they
/// were last published, each compare-and-set against the index's head), and
/// PUT it back only if the ETag is unchanged (`If-Match`, or
/// `If-None-Match: *` when creating). On a lost race, start over, up to
/// `max_attempts` times. Conflicting traces are reported and left as the
/// index has them. The merged file is scanned for secrets first.
fn publish_index(
    client: &store::Client,
    scrubber: &scrub::Scrubber,
    local_path: &Path,
    key: &str,
    max_attempts: u32,
    all: bool,
    quiet: bool,
) -> Result<()> {
    check_index_key(key, scrubber)?;
    let mut err = io::stderr().lock();
    let mut local = Catalog::open(local_path)?;
    for attempt in 1..=max_attempts.max(1) {
        let remote = client.get_named(key)?;
        let (mut index, upgraded) =
            Catalog::index_from_bytes(remote.as_ref().map(|(bytes, _)| bytes.as_slice()))?;
        let report = local.publish_into(&mut index, local_path, all)?;
        let bytes = index_write_bytes(&index, scrubber)?;
        for (trace_id, theirs, ours) in &report.conflicts {
            comment(
                &mut err,
                quiet,
                format_args!(
                    "conflict {trace_id}: the index has {theirs}, we have {ours}; left as is"
                ),
            );
        }
        let etag = remote.as_ref().map(|(_, etag)| etag.as_str());
        if !report.wrote() && !upgraded {
            local.mark_published(&report.applied)?;
            comment(
                &mut err,
                quiet,
                format_args!(
                    "index {key} already up to date ({} changed traces already there, {} conflicts)",
                    report.already,
                    report.conflicts.len()
                ),
            );
            return Ok(());
        }
        if client.put_named_if(key, &bytes, etag)? {
            local.mark_published(&report.applied)?;
            comment(
                &mut err,
                quiet,
                format_args!(
                    "published {key}: {} new, {} updated, {} already there, {} conflicts \
                     ({}, attempt {attempt})",
                    report.inserted,
                    report.updated,
                    report.already,
                    report.conflicts.len(),
                    cas::human_size(bytes.len() as u64)
                ),
            );
            return Ok(());
        }
        comment(
            &mut err,
            quiet,
            format_args!("index {key} changed while merging; retrying ({attempt}/{max_attempts})"),
        );
        std::thread::sleep(Duration::from_millis(250 << attempt.min(6)));
    }
    bail!("could not update {key}: it changed underneath {max_attempts} times");
}

fn check_index_key(key: &str, scrubber: &scrub::Scrubber) -> Result<()> {
    if scrubber.scan(key.as_bytes()).instances > 0 {
        bail!("index key contains restricted metadata");
    }
    Ok(())
}

/// Verify the complete image before publishing, including free space. Check
/// it before reporting row-specific diagnostics that might contain metadata.
fn index_write_bytes(index: &Catalog, scrubber: &scrub::Scrubber) -> Result<Vec<u8>> {
    let bytes = scan_index(index, scrubber)?;
    let problems = index.check()?;
    if !problems.is_empty() {
        bail!(
            "the index is invalid; refusing to upload it:\n  {}",
            problems.join("\n  ")
        );
    }
    Ok(bytes)
}

fn scan_index(index: &Catalog, scrubber: &scrub::Scrubber) -> Result<Vec<u8>> {
    let bytes = index.index_bytes()?;
    let found = scrubber.scan(&bytes);
    if found.instances > 0 {
        bail!(
            "the index contains secrets ({}); refusing to upload it",
            found.summary()
        );
    }
    index.check_scrub_policy(scrubber)?;
    Ok(bytes)
}

/// Uploads a consistent, scanned copy of the catalogue as a raw blob and
/// prints its CID.
fn snapshot_db(args: &DbArgs) -> Result<()> {
    let db = db_path(&args.db)?;
    if !db.is_file() {
        bail!("no catalogue at {}", db.display());
    }
    let config = store::Config::load()?;
    let scrubber = cas::build_scrubber(&args.secrets_file, &config)?;
    let client = store::Client::new(config)?;
    let bytes = scan_index(&Catalog::open(&db)?.index_snapshot()?, &scrubber)?;
    let (outcome, _) = cas::put_bytes(&scrubber, Some(&client), &bytes, true)?;
    let mut err = io::stderr().lock();
    let size = cas::human_size(outcome.bytes);
    match outcome.status {
        "exists" => comment(&mut err, args.quiet, format_args!("exists {}", outcome.cid)),
        status => comment(
            &mut err,
            args.quiet,
            format_args!("{status} {} ({size})", outcome.cid),
        ),
    }
    let mut out = io::stdout().lock();
    writeln!(out, "{}", outcome.cid).into_diagnostic()?;
    out.flush().into_diagnostic()
}

/// Rebuilds every trace's file rows in `cat` from its head record (fetched
/// and verified). Returns (traces rewritten, traces checked).
fn reindex_catalog(
    client: &store::Client,
    cat: &mut Catalog,
    scrubber: &scrub::Scrubber,
) -> Result<(usize, usize)> {
    let heads = cat.head_rows()?;
    let mut changed = 0;
    for head in &heads {
        if scrubber.scan(head.trace_id.as_bytes()).instances > 0 {
            bail!("retained trace identity does not satisfy the scrub policy");
        }
        let cid = Cid::parse(&head.cid).map_err(|e| miette!("{}: {e}", head.trace_id))?;
        let bytes = fetch(client, &cid)?;
        if scrubber.scan(&bytes).instances > 0 {
            bail!("retained trace snapshot does not satisfy the scrub policy");
        }
        let record = validate::decode_record(&cid, &bytes)
            .map_err(|e| miette!("{} {cid}: {e}", head.trace_id))?;
        let problems = validate::check_record(&record).errors;
        if !problems.is_empty() {
            bail!(
                "{} {cid} is not a valid snapshot record: {}",
                head.trace_id,
                problems.join("; ")
            );
        }
        let files = cat.replace_files(&head.trace_id, &validate::record_files(&record))?;
        let meta = cat.set_meta(&head.trace_id, validate::record_meta(&record).as_deref())?;
        if files || meta {
            changed += 1;
        }
    }
    Ok((changed, heads.len()))
}

/// `trace-archive traces reindex`: in place for `--db`, otherwise download the shared
/// index, rebuild it, and upload it with `If-Match` (retrying on races).
fn reindex_cmd(args: &ReindexArgs) -> Result<()> {
    let config = store::Config::load()?;
    let scrubber = cas::build_scrubber(&args.secrets_file, &config)?;
    let client = store::Client::new(config)?;
    let mut err = io::stderr().lock();
    if let Some(db) = &args.db {
        let (changed, total) = reindex_catalog(&client, &mut Catalog::open(db)?, &scrubber)?;
        comment(
            &mut err,
            args.quiet,
            format_args!(
                "reindexed {}: {changed} of {total} traces rewritten",
                db.display()
            ),
        );
        return Ok(());
    }
    check_index_key(&args.key, &scrubber)?;
    for attempt in 1..=args.max_attempts.max(1) {
        let Some((bytes, etag)) = client.get_named(&args.key)? else {
            bail!("no index at {} in the bucket", args.key);
        };
        let (mut index, upgraded) = Catalog::index_from_bytes(Some(&bytes))?;
        let (changed, total) = reindex_catalog(&client, &mut index, &scrubber)?;
        if changed == 0 && !upgraded {
            comment(
                &mut err,
                args.quiet,
                format_args!("index {} already consistent ({total} traces)", args.key),
            );
            return Ok(());
        }
        let out = index_write_bytes(&index, &scrubber)?;
        if client.put_named_if(&args.key, &out, Some(&etag))? {
            comment(
                &mut err,
                args.quiet,
                format_args!(
                    "reindexed {}: {changed} of {total} traces rewritten ({}, attempt {attempt})",
                    args.key,
                    cas::human_size(out.len() as u64)
                ),
            );
            return Ok(());
        }
        comment(
            &mut err,
            args.quiet,
            format_args!(
                "index {} changed while rebuilding; retrying ({attempt}/{})",
                args.key, args.max_attempts
            ),
        );
    }
    bail!("could not reindex {}: it kept changing", args.key);
}

/// Open a consistent view without changing the source or writing an index
/// that may contain legacy source digests to temporary storage.
fn index_view(
    db: Option<&Path>,
    key: &str,
    client: Option<&store::Client>,
) -> Result<(Catalog, String)> {
    if let Some(db) = db {
        let index = Catalog::open_read_only(db)?.index_snapshot()?;
        return Ok((index, db.display().to_string()));
    }
    let owned;
    let client = match client {
        Some(client) => client,
        None => {
            owned = store::Client::new(store::Config::load()?)?;
            &owned
        }
    };
    let Some((bytes, _)) = client.get_named(key)? else {
        bail!("no index at {key} in the bucket");
    };
    let (index, _) = Catalog::index_from_bytes(Some(&bytes))?;
    Ok((
        index,
        format!("{key} ({})", cas::human_size(bytes.len() as u64)),
    ))
}

/// `trace-archive traces stats`: the index's statistics, then the most recent traces,
/// on stdout.
fn stats_cmd(args: &StatsArgs) -> Result<()> {
    let (index, label) = index_view(args.index.db.as_deref(), &args.index.key, None)?;
    let mut out = io::stdout().lock();
    writeln!(out, "index: {label}").into_diagnostic()?;
    for line in validate::stats_lines(&index.stats()?) {
        writeln!(out, "{line}").into_diagnostic()?;
    }
    if args.recent > 0 {
        let order = match args.by {
            RecentBy::Started => "started_at",
            RecentBy::Updated => "updated_at",
            RecentBy::Ended => "ended_at",
        };
        let rows = index.recent(args.recent, order, args.kind.as_deref())?;
        writeln!(out).into_diagnostic()?;
        writeln!(
            out,
            "most recent {} by {}:",
            rows.len(),
            order.trim_end_matches("_at")
        )
        .into_diagnostic()?;
        let minute = |t: &Option<String>| {
            t.as_deref().map_or("-".to_owned(), |t| {
                t.chars().take(16).collect::<String>().replace('T', " ")
            })
        };
        let tokens = |n: Option<i64>| {
            n.map_or("-".to_owned(), |n| {
                if n >= 1_000_000 {
                    format!("{:.1}M", n as f64 / 1e6)
                } else if n >= 1_000 {
                    format!("{:.1}k", n as f64 / 1e3)
                } else {
                    n.to_string()
                }
            })
        };
        let table: Vec<[String; 9]> = rows
            .iter()
            .map(|r| {
                [
                    minute(&Some(r.updated_at.clone())),
                    minute(&r.started_at),
                    r.kind.clone(),
                    r.trace_id.clone(),
                    r.models.clone().unwrap_or_else(|| "-".into()),
                    r.files.to_string(),
                    cas::human_size(u64::try_from(r.bytes).unwrap_or(0)),
                    format!(
                        "{}/{}",
                        tokens(r.input_tokens.zip(r.cached_tokens).map(|(i, c)| i + c)),
                        tokens(r.output_tokens)
                    ),
                    r.machine.clone().unwrap_or_else(|| "-".into()),
                ]
            })
            .collect();
        let header = [
            "updated",
            "started",
            "kind",
            "trace",
            "models",
            "files",
            "size",
            "tokens in/out",
            "machine",
        ];
        let mut widths = header.map(str::len);
        for row in &table {
            for (w, cell) in widths.iter_mut().zip(row) {
                *w = (*w).max(cell.chars().count());
            }
        }
        let line = |cells: &[&str]| {
            cells
                .iter()
                .zip(widths)
                .map(|(c, w)| format!("{c:<w$}"))
                .collect::<Vec<_>>()
                .join("  ")
                .trim_end()
                .to_owned()
        };
        writeln!(out, "{}", line(&header)).into_diagnostic()?;
        for row in &table {
            let cells: Vec<&str> = row.iter().map(String::as_str).collect();
            writeln!(out, "{}", line(&cells)).into_diagnostic()?;
        }
    }
    out.flush().into_diagnostic()
}

/// `trace-archive traces query`: TSV on stdout (tabs and newlines inside values
/// escaped as `\t` and `\n`).
fn query_cmd(args: &QueryArgs) -> Result<()> {
    let (index, _) = index_view(args.index.db.as_deref(), &args.index.key, None)?;
    let (cols, rows) = index.query(&args.sql)?;
    let esc = |v: &str| {
        v.replace('\\', "\\\\")
            .replace('\t', "\\t")
            .replace('\n', "\\n")
    };
    let mut out = io::stdout().lock();
    if !args.no_header {
        writeln!(
            out,
            "{}",
            cols.iter().map(|c| esc(c)).collect::<Vec<_>>().join("\t")
        )
        .into_diagnostic()?;
    }
    for row in rows {
        writeln!(
            out,
            "{}",
            row.iter().map(|v| esc(v)).collect::<Vec<_>>().join("\t")
        )
        .into_diagnostic()?;
    }
    out.flush().into_diagnostic()
}

/// `trace-archive traces forget`: removes traces from the local catalogue and (unless
/// `--local-only`) from the shared index, by an ETag-conditional update.
/// Their CAS objects stay in the store.
fn forget_cmd(args: &ForgetArgs) -> Result<()> {
    let config = store::Config::load_for_scrub();
    let scrubber = cas::build_scrubber(&args.secrets_file, &config)?;
    if !args.local_only && !args.dry_run {
        check_index_key(&args.key, &scrubber)?;
    }
    let mut err = io::stderr().lock();
    let db = db_path(&args.db)?;
    let mut local = Catalog::open(&db)?;
    let mut ids = args.trace_ids.clone();
    if let Some(prefix) = &args.source_prefix {
        ids.extend(local.ids_with_source_prefix(prefix)?);
    }
    ids.sort();
    ids.dedup();
    if ids.is_empty() {
        bail!("nothing to forget: give trace ids or a --source-prefix that matches");
    }
    for id in &ids {
        comment(
            &mut err,
            args.quiet,
            format_args!("{}forget {id}", if args.dry_run { "dry-run " } else { "" }),
        );
    }
    if args.dry_run {
        return Ok(());
    }
    let n = local.forget(&ids)?;
    comment(
        &mut err,
        args.quiet,
        format_args!(
            "forgot {n} of {} traces locally ({})",
            ids.len(),
            db.display()
        ),
    );
    if args.local_only {
        return Ok(());
    }
    let client = store::Client::new(config)?;
    for attempt in 1..=5u32 {
        let Some((bytes, etag)) = client.get_named(&args.key)? else {
            comment(
                &mut err,
                args.quiet,
                format_args!("no shared index at {}", args.key),
            );
            return Ok(());
        };
        let (mut index, upgraded) = Catalog::index_from_bytes(Some(&bytes))?;
        let n = index.forget(&ids)?;
        if n == 0 && !upgraded {
            comment(
                &mut err,
                args.quiet,
                format_args!("none of them are in {}", args.key),
            );
            return Ok(());
        }
        let out = index_write_bytes(&index, &scrubber)?;
        if client.put_named_if(&args.key, &out, Some(&etag))? {
            comment(
                &mut err,
                args.quiet,
                format_args!("forgot {n} traces in {} (attempt {attempt})", args.key),
            );
            return Ok(());
        }
        comment(
            &mut err,
            args.quiet,
            format_args!("index changed while editing; retrying ({attempt}/5)"),
        );
    }
    bail!("could not update {}: it kept changing", args.key);
}

/// `trace-archive traces validate`: see [`validate`]. Exits with an error when the
/// index or any checked object is invalid.
fn validate_cmd(args: &ValidateArgs) -> Result<()> {
    let mut err = io::stderr().lock();
    let say = |err: &mut dyn Write, line: String| {
        let _ = writeln!(err, "# {line}");
    };
    let need_client = args.db.is_none() || !args.index_only;
    let client = if need_client {
        Some(store::Client::new(store::Config::load()?)?)
    } else {
        None
    };
    let (index, label) = index_view(args.db.as_deref(), &args.key, client.as_ref())?;
    let result = (|| -> Result<(usize, usize)> {
        say(
            &mut err,
            format!("index {label}: schema {}", catalog::SCHEMA_VERSION),
        );
        let problems = index.check()?;
        for p in &problems {
            say(&mut err, format!("INVALID index: {p}"));
        }
        for line in validate::stats_lines(&index.stats()?) {
            say(&mut err, line);
        }
        if args.index_only {
            return Ok((problems.len(), 0));
        }
        let client = client.as_ref().unwrap();
        let heads = index.head_rows()?;
        let seed = args.seed.unwrap_or_else(|| {
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos() as u64)
        });
        let chosen = match args.sample {
            Some(n) => {
                say(
                    &mut err,
                    format!(
                        "checking a sample of {} of {} records (--seed {seed})",
                        n.min(heads.len()),
                        heads.len()
                    ),
                );
                validate::sample(&heads, n, seed)
            }
            None => {
                say(&mut err, format!("checking all {} records", heads.len()));
                heads
            }
        };
        let mut errors = problems.len();
        let mut warnings = 0;
        let mut blobs: BTreeMap<Cid, i64> = BTreeMap::new();
        let mut prevs: BTreeSet<Cid> = BTreeSet::new();
        for head in &chosen {
            let mut bad = Vec::new();
            let record = Cid::parse(&head.cid)
                .map_err(|e| e.to_string())
                .and_then(|cid| match client.get(&cid) {
                    Ok(Some(bytes)) => validate::decode_record(&cid, &bytes),
                    Ok(None) => Err("record missing from the bucket".into()),
                    Err(e) => Err(format!("fetch failed: {e}")),
                });
            match record {
                Err(e) => bad.push(e),
                Ok(v) => {
                    let f = validate::check_record(&v);
                    bad.extend(f.errors);
                    for w in &f.warnings {
                        say(&mut err, format!("warning {}: {w}", head.trace_id));
                    }
                    warnings += f.warnings.len();
                    bad.extend(validate::compare(
                        &v,
                        head,
                        &index.file_rows(&head.trace_id)?,
                    ));
                    if validate::record_meta(&v) != index.meta_of(&head.trace_id)? {
                        bad.push("index meta differs from the record's harness object".into());
                    }
                    let (links, prev) = validate::links(&v);
                    for (c, size) in links {
                        blobs.insert(c, size);
                    }
                    prevs.extend(prev);
                }
            }
            if bad.is_empty() {
                if !args.quiet {
                    say(&mut err, format!("ok {} {}", head.trace_id, head.cid));
                }
            } else {
                for b in &bad {
                    say(
                        &mut err,
                        format!("INVALID {} {}: {b}", head.trace_id, head.cid),
                    );
                }
                errors += bad.len();
            }
        }
        // Linked objects, in parallel.
        let mut jobs: Vec<(Cid, Option<i64>)> =
            blobs.into_iter().map(|(c, s)| (c, Some(s))).collect();
        jobs.extend(prevs.into_iter().map(|c| (c, None)));
        let deep = args.deep;
        let next = std::sync::atomic::AtomicUsize::new(0);
        let failures = std::sync::Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for _ in 0..args.jobs.max(1) {
                scope.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((cid, size)) = jobs.get(i) else {
                            break;
                        };
                        let what = if size.is_some() { "blob" } else { "prev" };
                        let problem = if deep && size.is_some() {
                            match client.get(cid) {
                                Ok(Some(bytes)) if Cid::of(&bytes) != *cid => {
                                    Some("does not hash to its CID".to_owned())
                                }
                                Ok(Some(bytes)) if Some(bytes.len() as i64) != *size => {
                                    Some(format!(
                                        "is {} B, the record says {} B",
                                        bytes.len(),
                                        size.unwrap()
                                    ))
                                }
                                Ok(Some(_)) => None,
                                Ok(None) => Some("is missing".to_owned()),
                                Err(e) => Some(format!("fetch failed: {e}")),
                            }
                        } else {
                            match client.exists(cid) {
                                Ok(true) => None,
                                Ok(false) => Some("is missing".to_owned()),
                                Err(e) => Some(format!("HEAD failed: {e}")),
                            }
                        };
                        if let Some(p) = problem {
                            failures
                                .lock()
                                .unwrap()
                                .push(format!("INVALID {what} {cid} {p}"));
                        }
                    }
                });
            }
        });
        let failures = failures.into_inner().unwrap();
        for f in &failures {
            say(&mut err, f.clone());
        }
        errors += failures.len();
        let n_blobs = jobs.iter().filter(|j| j.1.is_some()).count();
        say(
            &mut err,
            format!(
                "validated {} records, {n_blobs} blobs ({}), {} prev links: {errors} errors, {warnings} warnings",
                chosen.len(),
                if deep {
                    "downloaded and re-hashed"
                } else {
                    "exist"
                },
                jobs.len() - n_blobs
            ),
        );
        Ok((errors, warnings))
    })();
    let (errors, _) = result?;
    if errors > 0 {
        bail!("validation found {errors} problems");
    }
    Ok(())
}

/// GETs `cid`, erroring if it is missing or does not hash to its CID.
fn fetch(client: &store::Client, cid: &Cid) -> Result<Vec<u8>> {
    let bytes = client
        .get(cid)?
        .ok_or_else(|| miette!("{cid} is not in the store"))?;
    if !cas::matches_cid(cid, &bytes) {
        bail!("{cid}: downloaded bytes do not match the CID");
    }
    Ok(bytes)
}

/// Fetches and decodes a snapshot record.
fn fetch_record(client: &store::Client, text: &str) -> Result<(Cid, Value)> {
    let cid = Cid::parse(text).map_err(|e| miette!("{text}: {e}"))?;
    if cid.codec != Codec::DagCbor {
        bail!("{cid} is a raw blob, not a dag-cbor snapshot record");
    }
    let bytes = fetch(client, &cid)?;
    let value = dagcbor::decode(&bytes).map_err(|e| miette!("{cid}: invalid dag-cbor: {e}"))?;
    Ok((cid, value))
}

fn show(args: &ShowArgs) -> Result<()> {
    let client = store::Client::new(store::Config::load()?)?;
    let (_, value) = fetch_record(&client, &args.cid)?;
    let text = serde_json::to_string_pretty(&dagcbor::to_json(&value)).into_diagnostic()?;
    let mut out = io::stdout().lock();
    writeln!(out, "{text}").into_diagnostic()?;
    out.flush().into_diagnostic()
}

/// A record path as a relative path under the export root: `/`-separated,
/// non-empty components, none `.` or `..`, no NUL or backslash.
fn safe_rel(path: &str) -> Result<PathBuf> {
    let bad = || miette!("unsafe path in snapshot record: {path:?}");
    if path.is_empty() || path.contains('\0') || path.contains('\\') {
        return Err(bad());
    }
    let mut out = PathBuf::new();
    for part in path.split('/') {
        if part.is_empty() || part == "." || part == ".." {
            return Err(bad());
        }
        out.push(part);
    }
    Ok(out)
}

/// The files of a snapshot record: (relative path, blob, size).
fn export_plan(value: &Value) -> Result<Vec<(PathBuf, Cid, u64)>> {
    let Value::Map(map) = value else {
        bail!("the record is not a map");
    };
    match map.get("$type") {
        Some(Value::Text(t)) if t == snapshot::TYPE => {}
        other => {
            return Err(miette!(
                "the record's $type is {other:?}, not {}",
                snapshot::TYPE
            ));
        }
    }
    let Some(Value::Array(files)) = map.get("files") else {
        bail!("the record has no files array");
    };
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(files.len());
    for file in files {
        let Value::Map(f) = file else {
            bail!("a files entry is not a map");
        };
        let (Some(Value::Text(path)), Some(Value::Link(blob))) = (f.get("path"), f.get("blob"))
        else {
            bail!("a files entry lacks path or blob");
        };
        let size = match f.get("size") {
            Some(Value::Int(n)) => u64::try_from(*n).map_err(|_| miette!("negative size"))?,
            _ => return Err(miette!("{path}: missing size")),
        };
        if !seen.insert(path.clone()) {
            bail!("duplicate path in snapshot record: {path:?}");
        }
        out.push((safe_rel(path)?, *blob, size));
    }
    Ok(out)
}

/// Downloads the record and every blob, verifying CIDs, into `output/<path>`.
fn export(args: &ExportArgs) -> Result<()> {
    let output = &args.output;
    if output.exists() {
        let mut rd = fs::read_dir(output)
            .into_diagnostic()
            .wrap_err_with(|| format!("{} is not a directory", output.display()))?;
        if rd.next().is_some() {
            bail!("{} is not empty", output.display());
        }
    }
    let client = store::Client::new(store::Config::load()?)?;
    let (cid, value) = fetch_record(&client, &args.cid)?;
    let plan = export_plan(&value)?;
    let mut err = io::stderr().lock();
    let mut total = 0;
    for (rel, blob, size) in &plan {
        let bytes = fetch(&client, blob)?;
        if bytes.len() as u64 != *size {
            bail!(
                "{}: blob {blob} has {} bytes, the record says {size}",
                rel.display(),
                bytes.len()
            );
        }
        let dest = output.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent)
                .into_diagnostic()
                .wrap_err_with(|| format!("could not create {}", parent.display()))?;
        }
        fs::write(&dest, &bytes)
            .into_diagnostic()
            .wrap_err_with(|| format!("could not write {}", dest.display()))?;
        total += size;
    }
    fs::create_dir_all(output).into_diagnostic()?;
    comment(
        &mut err,
        false,
        format_args!(
            "exported {cid}: {} files ({}) to {}",
            plan.len(),
            cas::human_size(total),
            output.display()
        ),
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::claude::tests::TempDir;
    use super::snapshot::SourceFile;
    use super::*;

    /// An in-memory object store.
    #[derive(Default)]
    struct Mem(std::sync::Mutex<BTreeMap<Cid, Vec<u8>>>);

    impl Store for Mem {
        fn exists(&self, cid: &Cid) -> Result<bool> {
            Ok(self.0.lock().unwrap().contains_key(cid))
        }
        fn put(&self, cid: &Cid, bytes: &[u8]) -> Result<()> {
            assert!(cas::matches_cid(cid, bytes), "stored bytes must match");
            self.0.lock().unwrap().insert(*cid, bytes.to_vec());
            Ok(())
        }
    }

    fn fake_token() -> String {
        format!("sk-ant-oat01-{}", "A".repeat(40))
    }

    fn trace_in(dir: &TempDir, id: &str, files: &[(&str, &str)]) -> Trace {
        trace_at(dir, id, files, "2026-01-02T03:04:05Z")
    }

    /// Like [`trace_in`], with the files' mtime: a rewrite needs a newer
    /// one to be seen as changed (ingest skips files whose mtime and size
    /// match the catalogue).
    fn trace_at(dir: &TempDir, id: &str, files: &[(&str, &str)], mtime: &str) -> Trace {
        let files = files
            .iter()
            .map(|(rel, content)| SourceFile {
                abs: dir.write(rel, content),
                rel: (*rel).to_owned(),
                role: "other",
                mtime: Some(mtime.to_owned()),
            })
            .collect();
        Trace {
            kind: "harbor-trial",
            harness: "harbor",
            trace_id: id.to_owned(),
            trial_name: Some("t1".to_owned()),
            files,
            source_path: dir.0.clone(),
            ..Trace::default()
        }
    }

    fn runner<'a>(
        scrubber: &'a scrub::Scrubber,
        store: Option<&'a dyn Store>,
        catalog: Option<Catalog>,
    ) -> Ingest<'a> {
        Ingest {
            scrubber,
            store,
            catalog,
            machine: "box".to_owned(),
            author: "someone@example.com".to_owned(),
            all_cids: false,
            quiet: false,
            seen_blobs: HashSet::new(),
            strict: false,
            jobs: 4,
            totals: Totals::default(),
        }
    }

    /// Runs one trace, returning (outcome, stdout, stderr).
    fn go(run: &mut Ingest<'_>, trace: &Trace) -> (Outcome, String, String) {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let outcome = run.trace(trace, &mut out, &mut err).unwrap();
        (
            outcome,
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        )
    }

    fn assert_contract(stdout: &str, stderr: &str) {
        for line in stdout.lines() {
            Cid::parse(line).unwrap_or_else(|e| panic!("stdout line {line:?}: {e}"));
        }
        for line in stderr.lines() {
            assert!(line.starts_with("# "), "stderr line {line:?}");
        }
    }

    fn record_of(store: &Mem, cid: &Cid) -> BTreeMap<String, Value> {
        let bytes = store
            .0
            .lock()
            .unwrap()
            .get(cid)
            .cloned()
            .expect("record stored");
        match dagcbor::decode(&bytes).unwrap() {
            Value::Map(m) => m,
            other => panic!("not a map: {other:?}"),
        }
    }

    #[test]
    fn ingest_new_then_unchanged() {
        let dir = TempDir::new("ingest-mod-a");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let cat = Catalog::open(&dir.0.join("db/traces.sqlite")).unwrap();
        let trace = trace_in(
            &dir,
            "harbor:job/t1",
            &[("a.txt", "hello"), ("b/c.log", "x")],
        );
        let mut run = runner(&scrubber, Some(&store), Some(cat));

        let (first, out, err) = go(&mut run, &trace);
        assert_contract(&out, &err);
        let Outcome::New(cid) = first else {
            panic!("{first:?}")
        };
        assert_eq!(cid.codec, Codec::DagCbor);
        assert_eq!(out, format!("{cid}\n"));
        assert!(err.contains(
            "harbor-trial harbor:job/t1: 2 files (6 B), 0 unchanged by mtime, 2 new blobs"
        ));
        assert!(err.ends_with(&format!("-> {cid}\n")));
        // Two blobs and the record.
        assert_eq!(store.0.lock().unwrap().len(), 3);
        let rec = record_of(&store, &cid);
        assert_eq!(rec["$type"], Value::Text(snapshot::TYPE.to_owned()));
        assert_eq!(rec["createdAt"], Value::Text("2026-01-02T03:04:05Z".into()));
        assert!(!rec.contains_key("prev"));

        let (second, out, err) = go(&mut run, &trace);
        assert_eq!(second, Outcome::Unchanged(cid));
        assert_eq!(out, "");
        assert_eq!(
            err,
            format!("# unchanged harbor-trial harbor:job/t1 -> {cid}\n")
        );

        run.all_cids = true;
        let (_, out, _) = go(&mut run, &trace);
        assert_eq!(out, format!("{cid}\n"));
        assert_eq!(run.totals.new, 1);
        assert_eq!(run.totals.unchanged, 2);
        assert_eq!(run.totals.new_blobs, 2);
    }

    #[test]
    fn unchanged_across_runs_and_prev_links() {
        let dir = TempDir::new("ingest-mod-b");
        let db = dir.0.join("traces.sqlite");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "v1")]);
        let first = {
            let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
            go(&mut run, &trace).0
        };
        let Outcome::New(first) = first else { panic!() };
        // A fresh run (new process, same catalogue) sees it unchanged and
        // skips uploading the known blob.
        let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        assert_eq!(go(&mut run, &trace).0, Outcome::Unchanged(first));
        assert_eq!(run.totals.new_blobs, 0);

        // Changed content: a new snapshot linking back.
        let changed = trace_at(
            &dir,
            "harbor:job/t1",
            &[("a.txt", "v2")],
            "2026-01-02T03:04:06Z",
        );
        let Outcome::New(second) = go(&mut run, &changed).0 else {
            panic!()
        };
        assert_ne!(second, first);
        assert_eq!(record_of(&store, &second)["prev"], Value::Link(first));
        // And that one is unchanged in turn (its prev is `first`).
        assert_eq!(go(&mut run, &changed).0, Outcome::Unchanged(second));
        let cat = run.catalog.as_ref().unwrap();
        assert_eq!(cat.latest("harbor:job/t1").unwrap(), Some(second));
        assert_eq!(cat.prev_of(&second).unwrap(), Some(Some(first)));
    }

    #[test]
    fn secrets_are_scrubbed_before_upload() {
        let dir = TempDir::new("ingest-mod-c");
        let token = fake_token();
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let trace = trace_in(
            &dir,
            "harbor:job/t1",
            &[("log.txt", &format!("{{\"auth\":\"{token}\"}}\n"))],
        );
        let mut run = runner(&scrubber, Some(&store), None);
        let (outcome, out, err) = go(&mut run, &trace);
        assert_contract(&out, &err);
        let Outcome::New(cid) = outcome else { panic!() };
        assert!(!err.contains(&token));
        assert!(err.contains("scrubbed 1 instances, 1 unique"));
        for bytes in store.0.lock().unwrap().values() {
            let text = String::from_utf8_lossy(bytes);
            assert!(!text.contains(&token), "secret reached the store");
        }
        let Value::Map(report) = &record_of(&store, &cid)["scrub"] else {
            panic!()
        };
        assert_eq!(report["instances"], Value::Int(1));
        assert_eq!(run.totals.report.instances, 1);
    }

    #[test]
    fn ingest_publishes_no_source_digest_or_restricted_metadata() {
        let dir = TempDir::new("ingest-scrub-index");
        let token = fake_token();
        let original = format!("auth: {token}\n");
        let digest = sha256_hex(original.as_bytes());
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let db = dir.0.join("traces.sqlite");
        let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        let mut trace = trace_in(&dir, "harbor:job", &[("log.txt", &original)]);
        let (_, stdout, stderr) = go(&mut run, &trace);
        let (mut shared, _) = Catalog::index_from_bytes(None).unwrap();
        let local = run.catalog.as_mut().unwrap();
        assert!(local.publish_into(&mut shared, &db, false).unwrap().wrote());
        let bytes = index_write_bytes(&shared, &scrubber).unwrap();
        let assert_clean = |bytes: &[u8]| {
            for value in [&token, &digest] {
                assert!(
                    !bytes
                        .windows(value.len())
                        .any(|window| window == value.as_bytes())
                );
            }
        };
        assert_clean(&fs::read(&db).unwrap());
        assert_clean(&bytes);
        assert_clean(stdout.as_bytes());
        assert_clean(stderr.as_bytes());
        assert!(shared.query("SELECT source_sha256 FROM files").is_err());
        assert!(
            !store
                .0
                .lock()
                .unwrap()
                .contains_key(&Cid::of(original.as_bytes()))
        );

        trace.trace_id = format!("harbor:{token}");
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let error = run.trace(&trace, &mut stdout, &mut stderr).unwrap_err();
        assert_clean(format!("{error:?}").as_bytes());
        assert!(stdout.is_empty());
        assert!(stderr.is_empty());
    }

    #[test]
    fn discovery_errors_do_not_print_restricted_paths() {
        #[derive(clap::Parser)]
        struct Cli {
            #[command(flatten)]
            args: IngestArgs,
        }
        let token = fake_token();
        let dir = TempDir::new("ingest-scrub-discovery");
        let path = dir.0.join(&token);
        let cli = <Cli as clap::Parser>::parse_from(["ingest", "--only", path.to_str().unwrap()]);
        let scrubber = scrub::Scrubber::new(Vec::new());
        let error = safe_discovery(&cli.args, &scrubber).unwrap_err();
        let error = format!("{error:?}");
        assert!(error.contains("could not discover traces"));
        assert!(!error.contains(&token));
    }

    #[test]
    fn record_with_a_secret_is_refused() {
        let dir = TempDir::new("ingest-mod-d");
        let token = fake_token();
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let mut trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "fine")]);
        trace.cwd = Some(format!("/tmp/{token}"));
        let mut run = runner(&scrubber, Some(&store), None);
        let error = run
            .trace(&trace, &mut Vec::new(), &mut Vec::new())
            .unwrap_err();
        let msg = format!("{error:?}");
        assert!(msg.contains("refusing to upload"), "{msg}");
        assert!(!msg.contains(&token));
        // Only the (clean) blob went up; the record did not.
        assert_eq!(store.0.lock().unwrap().len(), 1);
    }

    fn sha256_hex(bytes: &[u8]) -> String {
        use sha2::Digest;
        data_encoding::HEXLOWER.encode(&sha2::Sha256::digest(bytes))
    }

    #[test]
    fn harbor_experiment_runs_are_first_class() {
        let dir = TempDir::new("ingest-harbor-exp");
        let exp = "20261002-sol61-hyp-bytes";
        dir.write(
            &format!("{exp}/manifest.json"),
            r#"{"schema_version":1,"box":"harbor-framac","concurrency":1,"source_commit":"c3ab40c1","source_dirty":true,"task_sha256":"1e26","runs":[{}],"matrix":{"task":"silmaril/cn-hyp-bytes","models":["gpt-6.1-sol"]}}"#,
        );
        dir.write(&format!("{exp}/results.jsonl"), "{}\n");
        dir.write(
            &format!("{exp}/records/r1.json"),
            r#"{"label":"sol61","task":"silmaril/cn-hyp-bytes","agent":"codex","provider":"subscription","model":"gpt-6.1-sol","requested_reasoning_effort":"max","guided":false,"repetition":1,"reward":1.0,"whole_task_success":true,"criterion_met":null,"trial_status":"completed","worker_state":"completed","actual_model_charge_usd":null,"estimated_model_cost":{"usd":0.206566},"token_usage":{"input_tokens":100,"cached_input_tokens":60,"output_tokens":7},"source_commit":"c3ab40c1","source_dirty":true,"observed_session_models":["gpt-6.1-sol"],"trace_manifest_sha256":"MANIFEST"}"#,
        );
        let run = format!("{exp}/runs/r1");
        dir.write(
            &format!("{run}/plan.json"),
            r#"{"box":"harbor-framac","agent_timeout_seconds":600}"#,
        );
        dir.write(
            &format!("{run}/artifacts/summary.json"),
            r#"{"started_at_unix":1790904534.24,"finished_at_unix":1790904732.17,"state":"completed"}"#,
        );
        dir.write(&format!("{run}/artifacts/good.log"), "good");
        dir.write(&format!("{run}/artifacts/tampered.log"), "changed");
        let manifest = format!(
            r#"{{"schema_version":1,"scope":"x","files":[{{"path":"good.log","bytes":4,"sha256":"{}"}},{{"path":"tampered.log","bytes":8,"sha256":"{}"}},{{"path":"gone.log","bytes":1,"sha256":"{}"}}]}}"#,
            sha256_hex(b"good"),
            sha256_hex(b"original"),
            sha256_hex(b"x"),
        );
        dir.write(&format!("{run}/artifacts/trace-manifest.json"), &manifest);
        // The record names the manifest file's digest.
        let record = fs::read_to_string(dir.0.join(format!("{exp}/records/r1.json")))
            .unwrap()
            .replace("MANIFEST", &sha256_hex(manifest.as_bytes()));
        dir.write(&format!("{exp}/records/r1.json"), &record);

        let traces = harbor::discover(&[&dir.0]).unwrap();
        let ids: Vec<&str> = traces.iter().map(|t| t.trace_id.as_str()).collect();
        assert_eq!(
            ids,
            [
                format!("harbor-experiment:{exp}"),
                format!("harbor-run:{exp}/r1")
            ]
        );
        let (e, r) = (&traces[0], &traces[1]);
        // The experiment holds its own files only; the run holds runs/r1.
        assert!(e.files.iter().all(|f| !f.rel.starts_with("runs/")));
        assert_eq!(e.files.len(), 3);
        assert_eq!(e.meta["box"], Value::Text("harbor-framac".into()));
        assert_eq!(e.meta["date"], Value::Text("2026-10-02".into()));
        assert_eq!(e.meta["runs"], Value::Int(1));
        assert_eq!(e.task_name.as_deref(), Some("silmaril/cn-hyp-bytes"));
        assert_eq!(e.started_at.as_deref(), r.started_at.as_deref());
        assert_eq!(
            r.parent_session_id.as_deref(),
            Some(&*format!("harbor-experiment:{exp}"))
        );
        assert_eq!(r.models, ["gpt-6.1-sol"]);
        assert_eq!(r.agent.as_deref(), Some("codex"));
        assert_eq!(r.task_name.as_deref(), Some("silmaril/cn-hyp-bytes"));
        assert_eq!(
            r.usage,
            Some(snapshot::Usage {
                input: 40,
                cache_read: 60,
                cache_write: 0,
                output: 7
            })
        );
        for (k, v) in [
            ("reward", Value::Text("1.0".into())),
            ("estimatedCostUsd", Value::Text("0.206566".into())),
            ("effort", Value::Text("max".into())),
            ("guided", Value::Bool(false)),
            ("success", Value::Bool(true)),
            ("repetition", Value::Int(1)),
            ("agentTimeoutSeconds", Value::Int(600)),
            ("traceManifestMatches", Value::Bool(true)),
        ] {
            assert_eq!(r.meta.get(k), Some(&v), "{k}");
        }
        // criterion_met and the actual charge are null: omitted.
        assert!(!r.meta.contains_key("criterionMet") && !r.meta.contains_key("actualCostUsd"));
        assert_eq!(r.manifest.len(), 3);
        assert_eq!(r.manifest[0].rel, "artifacts/good.log");

        // Ingest the run: the manifest is checked against the raw bytes, the
        // record conforms to the lexicon, and the index exposes it typed.
        let db = dir.0.join("traces.sqlite");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        let Outcome::New(cid) = go(&mut run, r).0 else {
            panic!()
        };
        let rec = record_of(&store, &cid);
        let raw_manifest = sha256_hex(manifest.as_bytes());
        let expected_digest = sha256_hex(b"good");
        for bytes in store.0.lock().unwrap().values() {
            let text = String::from_utf8_lossy(bytes);
            assert!(!text.contains(&expected_digest));
            assert!(!text.contains(&raw_manifest));
        }
        let Value::Map(h) = &rec["harbor"] else {
            panic!()
        };
        let Value::Map(m) = &h["manifest"] else {
            panic!()
        };
        assert_eq!(
            (&m["files"], &m["verified"], &m["mismatched"], &m["missing"]),
            (
                &Value::Int(3),
                &Value::Int(1),
                &Value::Int(1),
                &Value::Int(1)
            )
        );
        let f = validate::check_record(&Value::Map(rec.clone()));
        assert!(f.errors.is_empty() && f.warnings.is_empty(), "{f:?}");
        let cat = run.catalog.as_ref().unwrap();
        let (cols, rows) = cat
            .query(
                "SELECT experiment, run, reward, estimated_cost_usd, success, guided, \
                 manifest_verified, manifest_mismatched, provider FROM harbor_runs",
            )
            .unwrap();
        assert_eq!(cols.len(), 9);
        assert_eq!(
            rows,
            [[
                exp,
                "r1",
                "1",
                "0.206566",
                "1",
                "0",
                "1",
                "1",
                "subscription"
            ]]
        );
        assert_eq!(
            validate::record_meta(&Value::Map(rec)),
            cat.meta_of(&r.trace_id).unwrap()
        );
    }

    #[test]
    fn identical_traces_under_different_ids_are_both_catalogued() {
        let dir = TempDir::new("ingest-mod-twins");
        let db = dir.0.join("traces.sqlite");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let a = trace_in(&dir, "harbor:a/job", &[("x.txt", "same")]);
        let mut b = a.clone();
        b.trace_id = "harbor:b/job".into();
        let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        let Outcome::New(ca) = go(&mut run, &a).0 else {
            panic!()
        };
        let Outcome::New(cb) = go(&mut run, &b).0 else {
            panic!("an identical trace under another id must still be catalogued")
        };
        assert_eq!(ca, cb);
        let cat = run.catalog.as_ref().unwrap();
        assert_eq!(cat.latest("harbor:a/job").unwrap(), Some(ca));
        assert_eq!(cat.latest("harbor:b/job").unwrap(), Some(cb));
        assert_eq!(go(&mut run, &b).0, Outcome::Unchanged(cb));
    }

    #[test]
    fn unchanged_traces_backfill_missing_source_info() {
        let dir = TempDir::new("ingest-mod-backfill");
        let db = dir.0.join("traces.sqlite");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "one"), ("b.txt", "two")]);
        let open = || runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        let Outcome::New(first) = go(&mut open(), &trace).0 else {
            panic!()
        };
        // Source info unknown (as for files catalogued without it).
        rusqlite::Connection::open(&db)
            .unwrap()
            .execute("UPDATE files SET source_bytes = NULL, scrub = NULL", [])
            .unwrap();
        let mut run = open();
        assert_eq!(go(&mut run, &trace).0, Outcome::Unchanged(first));
        assert_eq!(run.totals.reused, 0);
        // The re-read saved it, so the next run skips both files.
        let mut run = open();
        assert_eq!(go(&mut run, &trace).0, Outcome::Unchanged(first));
        assert_eq!(run.totals.reused, 2);
    }

    #[test]
    fn unchanged_mtime_and_size_skip_reading_and_strict_does_not() {
        let dir = TempDir::new("ingest-mod-mtime");
        let db = dir.0.join("traces.sqlite");
        // A known secret, so the skipped file's scrub counts must carry over
        // for the record to stay identical.
        let secret = "s".repeat(24);
        let scrubber = scrub::Scrubber::new(vec![scrub::Known {
            kind: "secret".into(),
            value: secret.clone(),
        }]);
        let store = Mem::default();
        let body = format!("token={secret}");
        let trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", &body), ("b.txt", "xy")]);
        let Outcome::New(first) = go(
            &mut runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap())),
            &trace,
        )
        .0
        else {
            panic!()
        };
        // Same mtime and size, different bytes: not re-read, so unchanged.
        let same_size = trace_in(&dir, "harbor:job/t1", &[("a.txt", &body), ("b.txt", "zz")]);
        let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        let (outcome, _, err) = go(&mut run, &same_size);
        assert_eq!(outcome, Outcome::Unchanged(first), "{err}");
        assert_eq!(run.totals.reused, 2);
        assert_eq!(run.totals.report.by_kind.get("secret"), Some(&(1, 1)));
        // --strict re-reads, and sees the new bytes.
        run.strict = true;
        let Outcome::New(strict) = go(&mut run, &same_size).0 else {
            panic!()
        };
        assert_ne!(strict, first);
        // A size change is noticed without --strict.
        let mut run = runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap()));
        let grown = trace_in(&dir, "harbor:job/t1", &[("a.txt", &body), ("b.txt", "xyz")]);
        let (outcome, _, err) = go(&mut run, &grown);
        assert!(matches!(outcome, Outcome::New(_)), "{err}");
        assert!(err.contains("1 unchanged by mtime"), "{err}");
        assert_eq!(run.totals.report.by_kind.get("secret"), Some(&(1, 1)));
    }

    #[test]
    fn dry_run_touches_nothing() {
        let dir = TempDir::new("ingest-mod-e");
        let db = dir.0.join("traces.sqlite");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "one"), ("b.txt", "one")]);
        // Seed the catalogue with a real run, then dry-run a changed trace.
        let Outcome::New(first) = go(
            &mut runner(&scrubber, Some(&store), Some(Catalog::open(&db).unwrap())),
            &trace,
        )
        .0
        else {
            panic!()
        };
        let objects = store.0.lock().unwrap().len();
        let ro = Catalog::open_read_only(&db).unwrap();
        let mut run = runner(&scrubber, None, Some(ro));
        let (outcome, out, err) = go(&mut run, &trace);
        assert_eq!(outcome, Outcome::Unchanged(first));
        assert_eq!(
            err,
            format!("# dry-run unchanged harbor-trial harbor:job/t1 -> {first}\n")
        );
        assert_eq!(out, "");
        let changed = trace_at(
            &dir,
            "harbor:job/t1",
            &[("a.txt", "one"), ("b.txt", "two")],
            "2026-01-02T03:04:06Z",
        );
        let (outcome, out, err) = go(&mut run, &changed);
        assert_contract(&out, &err);
        assert!(matches!(outcome, Outcome::New(_)));
        assert!(err.starts_with(
            "# dry-run harbor-trial harbor:job/t1: 2 files (6 B), 0 unchanged by mtime, 1 new blobs"
        ));
        assert_eq!(store.0.lock().unwrap().len(), objects);
        let cat = Catalog::open_read_only(&db).unwrap();
        assert_eq!(cat.latest("harbor:job/t1").unwrap(), Some(first));

        // With no catalogue at all, everything is new, and the same blob
        // in two paths counts once.
        let trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "one"), ("b.txt", "one")]);
        let mut run = runner(&scrubber, None, None);
        let (_, _, err) = go(&mut run, &trace);
        assert!(
            err.contains("2 files (6 B), 0 unchanged by mtime, 1 new blobs"),
            "{err}"
        );
        let mut err = Vec::new();
        run.total_line(&mut err);
        let err = String::from_utf8(err).unwrap();
        assert_eq!(
            err,
            "# dry-run total: 1 traces [harbor-trial:1] (1 new, 0 unchanged, 0 skipped), \
             2 files (6 B), 0 unchanged by mtime, 1 new blobs, scrubbed 0 instances, 0 unique\n"
        );
    }

    #[test]
    fn vanished_file_skips_the_trace() {
        let dir = TempDir::new("ingest-mod-f");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let mut trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "x")]);
        trace.files[0].abs = dir.0.join("gone.txt");
        let mut run = runner(&scrubber, Some(&store), None);
        let (outcome, out, err) = go(&mut run, &trace);
        assert_eq!(outcome, Outcome::Skipped);
        assert_eq!(out, "");
        assert!(err.starts_with("# skipped harbor-trial harbor:job/t1: could not read"));
        assert!(store.0.lock().unwrap().is_empty());
    }

    #[test]
    fn quiet_suppresses_comments_only() {
        let dir = TempDir::new("ingest-mod-g");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let trace = trace_in(&dir, "harbor:job/t1", &[("a.txt", "x")]);
        let mut run = runner(&scrubber, None, None);
        run.quiet = true;
        let (_, out, err) = go(&mut run, &trace);
        assert_eq!(err, "");
        assert_eq!(out.lines().count(), 1);
    }

    #[test]
    fn created_at_is_from_content() {
        let mut trace = Trace::default();
        let entry = |mtime: Option<&str>| Entry {
            rel: "a".into(),
            role: "other",
            mtime: mtime.map(str::to_owned),
            blob: Cid::of(b""),
            size: 0,
        };
        let entries = [
            entry(Some("2026-01-01T00:00:00Z")),
            entry(None),
            entry(Some("2026-03-01T00:00:00Z")),
        ];
        assert_eq!(created_at(&trace, &entries), "2026-03-01T00:00:00Z");
        trace.ended_at = Some("2025-01-01T00:00:00Z".into());
        assert_eq!(created_at(&trace, &[entry(None)]), "2025-01-01T00:00:00Z");
        // A naive end time is not a datetime: fall back to now.
        trace.ended_at = Some("2025-01-01T00:00:00.5".into());
        let now = created_at(&trace, &[entry(None)]);
        assert!(snapshot::is_datetime(&now) && now.len() == 20, "{now}");
        trace.ended_at = None;
        assert_eq!(created_at(&trace, &[]).len(), 20);
    }

    #[test]
    fn safe_rel_paths() {
        assert_eq!(
            safe_rel("a/b.txt").unwrap(),
            PathBuf::from("a").join("b.txt")
        );
        for bad in [
            "",
            "/etc/passwd",
            "a/../b",
            "..",
            ".",
            "a//b",
            "a/",
            "a\\b",
            "a\0b",
        ] {
            assert!(safe_rel(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn export_plan_reads_records() {
        let dir = TempDir::new("ingest-mod-h");
        let scrubber = scrub::Scrubber::new(Vec::new());
        let store = Mem::default();
        let trace = trace_in(&dir, "harbor:job/t1", &[("z.txt", "zz"), ("a/b.txt", "b")]);
        let Outcome::New(cid) = go(&mut runner(&scrubber, Some(&store), None), &trace).0 else {
            panic!()
        };
        let bytes = store.0.lock().unwrap()[&cid].clone();
        let plan = export_plan(&dagcbor::decode(&bytes).unwrap()).unwrap();
        let paths: Vec<_> = plan.iter().map(|(p, _, s)| (p.clone(), *s)).collect();
        assert_eq!(
            paths,
            [(PathBuf::from("a/b.txt"), 1), (PathBuf::from("z.txt"), 2)]
        );
        for (_, blob, _) in &plan {
            assert!(store.0.lock().unwrap().contains_key(blob));
        }

        let mut bad = BTreeMap::new();
        bad.insert("$type".to_owned(), Value::Text("something.else".into()));
        assert!(export_plan(&Value::Map(bad.clone())).is_err());
        bad.insert("$type".to_owned(), Value::Text(snapshot::TYPE.into()));
        let mut f = BTreeMap::new();
        f.insert("path".to_owned(), Value::Text("../x".into()));
        f.insert("blob".to_owned(), Value::Link(Cid::of(b"")));
        f.insert("size".to_owned(), Value::Int(0));
        bad.insert("files".to_owned(), Value::Array(vec![Value::Map(f)]));
        assert!(export_plan(&Value::Map(bad)).is_err());
    }

    fn only_trace_t(path: &Path) -> Result<Trace> {
        only_trace(path, &[])
    }

    #[test]
    fn only_paths_resolve() {
        let dir = TempDir::new("ingest-mod-i");
        dir.write("job/result.json", r#"{"id":"job-1"}"#);
        dir.write("job/config.json", "{}");
        dir.write("job/trial-a/result.json", r#"{"trial_name":"trial-a"}"#);
        dir.write("job/trial-a/trial.log", "log");
        let trial = only_trace_t(&dir.0.join("job/trial-a")).unwrap();
        assert_eq!(trial.kind, "harbor-trial");
        let job = only_trace_t(&dir.0.join("job")).unwrap();
        assert_eq!(job.kind, "harbor-job");
        let rollout = dir.write("rollout-2026-01-01T00-00-00-abc.jsonl", "");
        assert_eq!(only_trace_t(&rollout).unwrap().kind, "codex-session");
        let session = dir.write("slug/0000-session.jsonl", "");
        assert_eq!(only_trace_t(&session).unwrap().kind, "claude-session");
        assert!(only_trace_t(&dir.0.join("nothing-here")).is_err());
        assert!(only_trace_t(&dir.0.join("job/config.json")).is_err());
    }

    #[test]
    fn merge_report_sums_kinds() {
        let mut a = scrub::Report::default();
        let mut b = scrub::Report {
            instances: 3,
            unique: 2,
            ..Default::default()
        };
        b.by_kind.insert("k1".into(), (2, 1));
        b.by_kind.insert("k2".into(), (1, 1));
        merge_report(&mut a, &b);
        merge_report(&mut a, &b);
        assert_eq!(a.instances, 6);
        assert_eq!(a.unique, 4);
        assert_eq!(a.by_kind["k1"], (4, 2));
    }
}

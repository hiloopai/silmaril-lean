//! `trace-archive cas`: a content-addressed store on Cloudflare R2 (bucket `cas-v1`,
//! keys `blake3/<base32 digest>/bytes`), with secrets scrubbed before upload.
//! The store is keyed by digest alone; CIDs name hashes on the command line
//! and in BDASL records.
//!
//! Output contract: stdout carries data only (one CID per line for `put`,
//! object bytes for `get` without `-o`); stderr carries only `#`-prefixed
//! comment lines, which `--quiet` suppresses. Errors go through miette.

pub mod cid;
pub mod dagcbor;
pub mod hashlist;
pub mod scrub;
pub mod sigv4;
pub mod store;

use clap::{Args as ClapArgs, Subcommand};
use covalence_cas_profile::Store;
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};

#[derive(ClapArgs)]
pub struct Args {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Scrub, hash and upload files (or stdin); prints one CID per line
    Put(PutArgs),
    /// Download objects by CID (from arguments, or a hash list on stdin with `-`)
    Get(GetArgs),
    /// Check a configured Covalence store's ID and print it
    Open {
        /// Name or hexadecimal ID from the Covalence config
        store: String,
    },
    /// Download and re-hash objects, checking they match their CIDs
    Verify(VerifyArgs),
    /// Store the cas-v1 key in ~/.config/silmaril/cas.env (mode 0600)
    Login(LoginArgs),
    /// Print the CID of files without scrubbing or uploading
    Hash(HashArgs),
}

#[derive(ClapArgs)]
pub struct PutArgs {
    /// Files to upload; `-` (or none) reads stdin
    pub files: Vec<PathBuf>,
    /// Don't modify anything; warn about secrets found, and upload as-is
    #[arg(long, conflicts_with = "confirm_scrub")]
    pub no_scrub: bool,
    /// When a secret is found, ask on the TTY: scrub / upload as-is / skip
    #[arg(long)]
    pub confirm_scrub: bool,
    /// Scrub, hash and report, but upload nothing
    #[arg(long)]
    pub dry_run: bool,
    /// Extra env file of known secret values to scrub
    #[arg(long)]
    pub secrets_file: Vec<PathBuf>,
    /// Suppress `#` comment lines on stderr
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct GetArgs {
    /// Name or hexadecimal ID from the Covalence config
    #[arg(long)]
    pub store: Option<String>,
    /// CIDs (or bare BLAKE3 hex); `-` reads a hash list from stdin
    #[arg(required = true)]
    pub cids: Vec<String>,
    /// Write each object to DIR/<cid> instead of stdout
    #[arg(long, short)]
    pub output: Option<PathBuf>,
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct VerifyArgs {
    /// CIDs (or bare BLAKE3 hex); `-` reads a hash list from stdin
    #[arg(required = true)]
    pub cids: Vec<String>,
    #[arg(long, short)]
    pub quiet: bool,
}

#[derive(ClapArgs)]
pub struct LoginArgs {
    /// Read the key line from this file instead of the environment or stdin
    #[arg(long)]
    pub from: Option<PathBuf>,
    /// Only check the stored key (HEAD on a missing object must give 404)
    #[arg(long)]
    pub check: bool,
}

#[derive(ClapArgs)]
pub struct HashArgs {
    pub files: Vec<PathBuf>,
}

pub fn run(args: Args) -> Result<()> {
    match args.command {
        Command::Put(a) => put(&a).map(|_| ()),
        Command::Get(a) => get(&a),
        Command::Open { store } => {
            println!("{}", Store::open(&store).into_diagnostic()?.id());
            Ok(())
        }
        Command::Verify(a) => verify(&a),
        Command::Login(a) => login(&a),
        Command::Hash(a) => hash(&a),
    }
}

/// The outcome of putting one input.
#[derive(Debug, Clone)]
pub struct PutOutcome {
    pub cid: cid::Cid,
    pub bytes: u64,
    pub report: scrub::Report,
    /// `uploaded`, `exists`, `dry-run`, or `skipped`.
    pub status: &'static str,
}

/// Library entry point shared with `trace-archive traces`: scrub (unless `no_scrub`),
/// hash, and upload one buffer (HEAD first; skip when it exists). With
/// `client = None`, behaves as a dry run.
pub fn put_bytes(
    scrubber: &scrub::Scrubber,
    client: Option<&store::Client>,
    data: &[u8],
    no_scrub: bool,
) -> Result<(PutOutcome, Vec<u8>)> {
    let (out, report) = if no_scrub {
        (data.to_vec(), scrubber.scan(data))
    } else {
        scrubber.scrub(data)
    };
    let cid = cid::Cid::of(&out);
    let status = match client {
        None => "dry-run",
        Some(client) if client.exists(&cid)? => "exists",
        Some(client) => {
            client.put(&cid, &out)?;
            "uploaded"
        }
    };
    let outcome = PutOutcome {
        cid,
        bytes: out.len() as u64,
        report,
        status,
    };
    Ok((outcome, out))
}

/// A human-readable size, base 1000: `512 B`, `1.5 KB`, `12.0 MB`, `3.2 GB`
/// (GB is the largest unit).
pub fn human_size(bytes: u64) -> String {
    const UNITS: [&str; 3] = ["KB", "MB", "GB"];
    if bytes < 1000 {
        return format!("{bytes} B");
    }
    let mut value = bytes as f64 / 1e3;
    let mut unit = 0;
    // Move up a unit while the rounded value would read `1000.0` or more.
    while unit + 1 < UNITS.len() && value >= 999.95 {
        value /= 1e3;
        unit += 1;
    }
    format!("{value:.1} {}", UNITS[unit])
}

/// Prints a `#` comment line on stderr unless `quiet`.
fn comment(quiet: bool, line: std::fmt::Arguments<'_>) {
    if !quiet {
        eprintln!("# {line}");
    }
}

/// One input to `put` or `hash`: a display name and its bytes.
fn read_inputs(files: &[PathBuf]) -> Result<Vec<(String, Vec<u8>)>> {
    let stdin = || -> Result<(String, Vec<u8>)> {
        let mut buf = Vec::new();
        io::stdin()
            .lock()
            .read_to_end(&mut buf)
            .into_diagnostic()
            .wrap_err("could not read stdin")?;
        Ok(("<stdin>".to_owned(), buf))
    };
    if files.is_empty() {
        return Ok(vec![stdin()?]);
    }
    files
        .iter()
        .map(|path| {
            if path.as_os_str() == "-" {
                stdin()
            } else {
                let bytes = fs::read(path)
                    .into_diagnostic()
                    .wrap_err_with(|| format!("could not read {}", path.display()))?;
                Ok((path.display().to_string(), bytes))
            }
        })
        .collect()
}

/// Load the current policy from credential files, `--secrets-file` arguments,
/// and the environment. Default files may be absent. Present files and explicit
/// paths must be readable UTF-8.
pub(crate) fn build_scrubber(
    secrets_files: &[PathBuf],
    config: &store::Config,
) -> Result<scrub::Scrubber> {
    let credentials = std::env::var_os("SILMARIL_CAS_CREDENTIALS")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from);
    let mut known = Vec::new();
    for (index, path) in scrub::Scrubber::default_secret_files().iter().enumerate() {
        if credentials.as_ref() == Some(path) {
            continue;
        }
        match path.symlink_metadata() {
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            result => result
                .and_then(|_| read_policy_file(path))
                .map(|values| known.extend(values))
                .into_diagnostic()
                .wrap_err_with(|| {
                    format!("could not read default scrub policy file #{}", index + 1)
                })?,
        }
    }
    if let Some(path) = credentials {
        known.extend(
            read_policy_file(&path)
                .into_diagnostic()
                .wrap_err("could not read SILMARIL_CAS_CREDENTIALS for scrub policy")?,
        );
    }
    for (index, path) in secrets_files.iter().enumerate() {
        // File names and contents may contain values from the policy that failed to load.
        known.extend(
            read_policy_file(path)
                .into_diagnostic()
                .wrap_err_with(|| format!("could not read --secrets-file #{}", index + 1))?,
        );
    }
    known.extend(known_from_process_env(&|name| std::env::var(name).ok()));
    if let Some(creds) = &config.creds {
        known.push(scrub::Known {
            kind: "r2-access-key-id".to_owned(),
            value: creds.access_key_id.clone(),
        });
        known.push(scrub::Known {
            kind: "r2-secret".to_owned(),
            value: creds.secret_access_key.clone(),
        });
    }
    Ok(scrub::Scrubber::new(known))
}

fn read_policy_file(path: &Path) -> io::Result<Vec<scrub::Known>> {
    if !path.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a regular file",
        ));
    }
    scrub::Scrubber::read_env_file(path)
}

/// Credential variables whose values, when set in the environment, are
/// known secrets too. `config.creds` holds only the derived R2 key, so
/// without this a `SILMARIL_CAS_API_TOKEN` given in the environment (as a
/// prized workspace secret mounts it) would not be scrubbed.
const ENV_SECRET_VARS: [&str; 7] = [
    "CLAUDE_CODE_OAUTH_TOKEN",
    "ANTHROPIC_API_KEY",
    "CLOUDFLARE_API_TOKEN",
    "OPENROUTER_API_KEY",
    "AWS_ACCESS_KEY_ID",
    "AWS_SECRET_ACCESS_KEY",
    "AWS_SESSION_TOKEN",
];

/// Known values from the credential variables set in `env` (the CAS ones
/// and [`ENV_SECRET_VARS`]), classified as in env files.
fn known_from_process_env(env: &dyn Fn(&str) -> Option<String>) -> Vec<scrub::Known> {
    let set: Vec<(&str, String)> = SECRET_VARS
        .iter()
        .chain(ENV_SECRET_VARS.iter())
        .filter_map(|&name| env(name).map(|v| (name, v)))
        .collect();
    scrub::Scrubber::known_from_vars(set.iter().map(|(n, v)| (*n, v.as_str())))
}

/// What to do with an input in which secrets were found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Choice {
    Scrub,
    AsIs,
    Skip,
}

fn parse_choice(answer: &str) -> Option<Choice> {
    match answer.trim().to_ascii_lowercase().as_str() {
        "" | "s" | "scrub" => Some(Choice::Scrub),
        "u" | "upload" | "as-is" => Some(Choice::AsIs),
        "k" | "skip" => Some(Choice::Skip),
        _ => None,
    }
}

type Tty = (Box<dyn BufRead>, Box<dyn Write>);

fn open_dev_tty() -> io::Result<Tty> {
    let tty = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open("/dev/tty")?;
    let writer = tty.try_clone()?;
    Ok((Box::new(io::BufReader::new(tty)), Box::new(writer)))
}

/// Asks on the terminal what to do with `name`, in which `report` found
/// secrets (the prompt shows only counts and kinds). End of input means the
/// default, scrub. Without a terminal, errors.
fn confirm(
    name: &str,
    report: &scrub::Report,
    open: impl FnOnce() -> io::Result<Tty>,
) -> Result<Choice> {
    let (mut input, mut output) = open().map_err(|error| {
        miette!(
            "--confirm-scrub needs a terminal to ask on, but /dev/tty is unavailable ({error}); \
             pass --no-scrub to upload as-is, or nothing to scrub automatically"
        )
    })?;
    let mut ask = || -> io::Result<Option<Choice>> {
        write!(
            output,
            "{name}: found {}. [s]crub / [u]pload as-is / s[k]ip? [s] ",
            report.summary()
        )?;
        output.flush()?;
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            writeln!(output)?;
            return Ok(Some(Choice::Scrub));
        }
        Ok(parse_choice(&line))
    };
    loop {
        match ask()
            .into_diagnostic()
            .wrap_err("could not ask on the terminal")?
        {
            Some(choice) => return Ok(choice),
            None => continue,
        }
    }
}

/// `trace-archive cas put`: per input, a `# scrubbed …` line (or with `--no-scrub` a
/// `# WARNING: found N secrets (kinds…)` line) when anything was found, then
/// `# uploaded <cid> (<size>)` / `# exists <cid>` / `# dry-run <cid> (<size>)`
/// on stderr, and the CID on stdout. Sizes are human-readable (B, KB, MB, GB;
/// 1 decimal place, base 1000). `--confirm-scrub` prompts only when a secret
/// was found, reading the answer from /dev/tty (`[s]crub / [u]pload as-is /
/// s[k]ip`, default scrub); without a TTY it errors, telling the user to pass
/// `--no-scrub` or nothing. With `--dry-run` no credentials are needed.
pub fn put(args: &PutArgs) -> Result<Vec<PutOutcome>> {
    let config = store::Config::load_for_scrub();
    let client = if args.dry_run {
        None
    } else {
        Some(store::Client::new(config.clone())?)
    };
    let scrubber = build_scrubber(&args.secrets_file, &config)?;
    let quiet = args.quiet;
    let mut outcomes = Vec::new();
    let mut stdout = io::stdout().lock();
    for (name, data) in read_inputs(&args.files)? {
        let mut no_scrub = args.no_scrub;
        if args.confirm_scrub {
            let found = scrubber.scan(&data);
            if found.instances > 0 {
                match confirm(&name, &found, open_dev_tty)? {
                    Choice::Scrub => no_scrub = false,
                    Choice::AsIs => no_scrub = true,
                    Choice::Skip => {
                        comment(
                            quiet,
                            format_args!("skipped {name}: found {}", found.summary()),
                        );
                        outcomes.push(PutOutcome {
                            cid: cid::Cid::of(&data),
                            bytes: data.len() as u64,
                            report: found,
                            status: "skipped",
                        });
                        continue;
                    }
                }
            }
        }
        let (outcome, _) = put_bytes(&scrubber, client.as_ref(), &data, no_scrub)
            .wrap_err_with(|| format!("could not put {name}"))?;
        let report = &outcome.report;
        if report.instances > 0 {
            if no_scrub {
                comment(
                    quiet,
                    format_args!(
                        "WARNING: found {} secrets ({}) in {name}; uploading as-is",
                        report.instances,
                        report.kinds()
                    ),
                );
            } else {
                comment(
                    quiet,
                    format_args!("scrubbed {} in {name}", report.summary()),
                );
            }
        }
        let size = human_size(outcome.bytes);
        match outcome.status {
            "exists" => comment(quiet, format_args!("exists {}", outcome.cid)),
            status => comment(quiet, format_args!("{status} {} ({size})", outcome.cid)),
        }
        writeln!(stdout, "{}", outcome.cid).into_diagnostic()?;
        stdout.flush().into_diagnostic()?;
        outcomes.push(outcome);
    }
    Ok(outcomes)
}

/// Collects CIDs from arguments, where `-` means a hash list on stdin.
fn read_cids(args: &[String]) -> Result<Vec<cid::Cid>> {
    let mut out = Vec::new();
    for arg in args {
        if arg == "-" {
            let mut text = String::new();
            io::stdin()
                .lock()
                .read_to_string(&mut text)
                .into_diagnostic()
                .wrap_err("could not read a hash list from stdin")?;
            out.extend(hashlist::parse(&text).map_err(|e| miette!("hash list on stdin: {e}"))?);
        } else {
            out.push(cid::Cid::parse(arg).map_err(|e| miette!("{arg}: {e}"))?);
        }
    }
    Ok(out)
}

/// Writes `bytes` to `path` via a temp file in the same directory.
fn write_atomic(path: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = path.with_extension(format!("tmp-{}", std::process::id()));
    fs::write(&tmp, bytes)
        .and_then(|()| fs::rename(&tmp, path))
        .into_diagnostic()
        .wrap_err_with(|| format!("could not write {}", path.display()))
}

/// Whether `bytes` hash to `cid` (under its own codec).
pub(crate) fn matches_cid(cid: &cid::Cid, bytes: &[u8]) -> bool {
    cid::Cid::with_codec(cid.codec, bytes) == *cid
}

/// `trace-archive cas get`: objects to stdout (concatenated) or to `-o DIR/<cid>`; each
/// download is re-hashed and a mismatch is an error. Missing objects are an
/// error naming the CID (after attempting the others).
fn get(args: &GetArgs) -> Result<()> {
    enum Reader {
        Legacy(store::Client),
        Named(Store),
    }

    let cids = read_cids(&args.cids)?;
    let reader = match &args.store {
        Some(store) => Reader::Named(Store::open(store).into_diagnostic()?),
        None => Reader::Legacy(store::Client::new(store::Config::load()?)?),
    };
    if let Some(dir) = &args.output {
        fs::create_dir_all(dir)
            .into_diagnostic()
            .wrap_err_with(|| format!("could not create {}", dir.display()))?;
    }
    let mut failed = Vec::new();
    let mut stdout = io::stdout().lock();
    for cid in &cids {
        let legacy_bytes;
        let checked_bytes;
        let bytes = match &reader {
            Reader::Legacy(client) => {
                legacy_bytes = client.get(cid)?;
                legacy_bytes.as_deref()
            }
            Reader::Named(store) => {
                checked_bytes = store.get(&cid.digest).into_diagnostic()?;
                checked_bytes.as_deref()
            }
        };
        let Some(bytes) = bytes else {
            comment(args.quiet, format_args!("MISSING {cid}"));
            failed.push(format!("missing {cid}"));
            continue;
        };
        if matches!(reader, Reader::Legacy(_)) && !matches_cid(cid, bytes) {
            comment(args.quiet, format_args!("MISMATCH {cid}"));
            failed.push(format!("mismatch {cid}"));
            continue;
        }
        match &args.output {
            Some(dir) => write_atomic(&dir.join(cid.to_string()), bytes)?,
            None => stdout.write_all(bytes).into_diagnostic()?,
        }
        comment(
            args.quiet,
            format_args!("got {cid} ({})", human_size(bytes.len() as u64)),
        );
    }
    stdout.flush().into_diagnostic()?;
    if !failed.is_empty() {
        bail!(
            "{} of {} objects failed: {}",
            failed.len(),
            cids.len(),
            failed.join(", ")
        );
    }
    Ok(())
}

/// `trace-archive cas verify`: `# ok <cid>` / `# MISSING <cid>` / `# MISMATCH <cid>`
/// per CID on stderr, then an error if any failed.
fn verify(args: &VerifyArgs) -> Result<()> {
    let cids = read_cids(&args.cids)?;
    let client = store::Client::new(store::Config::load()?)?;
    let mut failed = 0;
    for cid in &cids {
        match client.get(cid)? {
            None => {
                comment(args.quiet, format_args!("MISSING {cid}"));
                failed += 1;
            }
            Some(bytes) if !matches_cid(cid, &bytes) => {
                comment(args.quiet, format_args!("MISMATCH {cid}"));
                failed += 1;
            }
            Some(_) => comment(args.quiet, format_args!("ok {cid}")),
        }
    }
    if failed > 0 {
        bail!("{failed} of {} objects failed verification", cids.len());
    }
    Ok(())
}

/// The credential variables `login` manages; any of them already in cas.env
/// is replaced by the new key.
const SECRET_VARS: [&str; 5] = [
    "SILMARIL_CAS_KEY",
    "SILMARIL_CAS_ACCESS_KEY_ID",
    "SILMARIL_CAS_SECRET_ACCESS_KEY",
    "SILMARIL_CAS_API_TOKEN",
    "SILMARIL_CAS_TOKEN_ID",
];

/// Whether `vars` hold a complete credential set.
fn has_creds(vars: &BTreeMap<String, String>) -> bool {
    store::Config::from_vars(&|_| None, vars, "")
        .creds
        .is_some()
}

/// Parses key input: `NAME=VALUE` lines (only `SILMARIL_CAS_*` variables are
/// kept) or a bare `<access-key-id>:<secret>` line. Errors never quote the
/// input.
fn parse_key_input(text: &str) -> Result<BTreeMap<String, String>> {
    let mut vars: BTreeMap<String, String> = store::parse_env_file(text)
        .into_iter()
        .filter(|(k, v)| k.starts_with("SILMARIL_CAS_") && !v.is_empty())
        .collect();
    if !vars.keys().any(|k| SECRET_VARS.contains(&k.as_str())) {
        let bare: Vec<&str> = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#') && !l.contains('='))
            .collect();
        if let [line] = bare.as_slice() {
            vars.insert("SILMARIL_CAS_KEY".to_owned(), (*line).to_owned());
        }
    }
    if !has_creds(&vars) {
        bail!(
            "no usable CAS key in the input: expected SILMARIL_CAS_KEY=<id>:<secret>, \
             SILMARIL_CAS_ACCESS_KEY_ID + SILMARIL_CAS_SECRET_ACCESS_KEY, \
             SILMARIL_CAS_API_TOKEN + SILMARIL_CAS_TOKEN_ID, or a bare <id>:<secret> line"
        );
    }
    Ok(vars)
}

/// The key from the environment: `SILMARIL_CAS_KEY`, or
/// `SILMARIL_CAS_API_TOKEN` with `SILMARIL_CAS_TOKEN_ID`.
fn key_from_env(env: &dyn Fn(&str) -> Option<String>) -> Option<BTreeMap<String, String>> {
    let get = |name: &str| {
        env(name)
            .map(|v| v.trim().to_owned())
            .filter(|v| !v.is_empty())
    };
    let mut vars = BTreeMap::new();
    if let Some(key) = get("SILMARIL_CAS_KEY") {
        vars.insert("SILMARIL_CAS_KEY".to_owned(), key);
    } else if let (Some(token), Some(id)) =
        (get("SILMARIL_CAS_API_TOKEN"), get("SILMARIL_CAS_TOKEN_ID"))
    {
        vars.insert("SILMARIL_CAS_API_TOKEN".to_owned(), token);
        vars.insert("SILMARIL_CAS_TOKEN_ID".to_owned(), id);
    }
    has_creds(&vars).then_some(vars)
}

/// The new cas.env text: the existing lines that do not assign a credential
/// variable or one of `new`'s variables (comments and other variables are
/// kept, in order), then `new`'s assignments.
fn merge_env_file(existing: &str, new: &BTreeMap<String, String>) -> String {
    let assigned = |line: &str| -> Option<String> {
        let line = line.trim();
        if line.starts_with('#') {
            return None;
        }
        let line = line.strip_prefix("export ").unwrap_or(line);
        line.split_once('=').map(|(k, _)| k.trim().to_owned())
    };
    let mut out = String::new();
    for line in existing.lines() {
        if let Some(name) = assigned(line)
            && (SECRET_VARS.contains(&name.as_str()) || new.contains_key(&name))
        {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    if out.trim().is_empty() {
        out = "# trace-archive cas: key for the cas-v1 bucket (written by `trace-archive cas login`)\n".to_owned();
    }
    for (name, value) in new {
        out.push_str(&format!("{name}={value}\n"));
    }
    out
}

/// Writes `contents` to `path` atomically with mode 0600: a temp file in the
/// same directory is created 0600 before any bytes are written, then renamed.
fn write_private(path: &Path, contents: &str) -> Result<()> {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    let dir = path
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(dir)
        .into_diagnostic()
        .wrap_err_with(|| format!("could not create {}", dir.display()))?;
    let name = path
        .file_name()
        .ok_or_else(|| miette!("not a file path: {}", path.display()))?
        .to_string_lossy();
    let tmp = dir.join(format!(".{name}.tmp-{}", std::process::id()));
    let result = (|| -> io::Result<()> {
        let _ = fs::remove_file(&tmp);
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&tmp)?;
        // The umask cannot widen 0600, but make sure regardless.
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
        file.write_all(contents.as_bytes())?;
        file.sync_all()?;
        fs::rename(&tmp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
        .into_diagnostic()
        .wrap_err_with(|| format!("could not write {}", path.display()))
}

/// Stores `vars` in the cas.env at `path`, merging with what is there.
fn store_key(path: &Path, vars: &BTreeMap<String, String>) -> Result<()> {
    let existing = fs::read_to_string(path).unwrap_or_default();
    write_private(path, &merge_env_file(&existing, vars))
}

/// Reads key lines from stdin; on a terminal, prompts on stderr and turns
/// off echo while reading (best effort, via `stty`).
fn read_key_from_stdin() -> Result<String> {
    let interactive = io::stdin().is_terminal();
    let stty = |arg: &str| {
        if let Ok(tty) = fs::File::open("/dev/tty") {
            let _ = std::process::Command::new("stty")
                .arg(arg)
                .stdin(tty)
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status();
        }
    };
    if interactive {
        eprintln!(
            "# paste the cas-v1 key (SILMARIL_CAS_KEY=<id>:<secret>, other NAME=VALUE lines, \
             or a bare <id>:<secret>), then press Ctrl-D; input is not echoed"
        );
        stty("-echo");
    }
    let mut text = String::new();
    let result = io::stdin().lock().read_to_string(&mut text);
    if interactive {
        stty("echo");
        // Input was not echoed, so the cursor is still at a line start; the
        // acknowledgement is a `#` line, per the stderr contract.
        eprintln!("# read {} line(s)", text.lines().count());
    }
    result
        .into_diagnostic()
        .wrap_err("could not read the key from stdin")?;
    Ok(text)
}

/// Probes the bucket with the configured key.
fn check_key(config: store::Config) -> Result<()> {
    let target = format!("{}/{}", config.endpoint, config.bucket);
    let source = config.creds_source.clone();
    let status = store::Client::new(config)?.probe()?;
    match status {
        404 => {
            eprintln!("# key works (HTTP 404 on a missing object; key from {source})");
            Ok(())
        }
        401 | 403 => Err(miette!(
            "the CAS key was rejected by {target} (HTTP {status}; key from {source})"
        )),
        status => Err(miette!(
            "unexpected HTTP {status} probing {target} (key from {source})"
        )),
    }
}

/// `trace-archive cas login`: finds the key in, in order, `--from FILE`, the
/// environment (`SILMARIL_CAS_KEY`, or `SILMARIL_CAS_API_TOKEN` with
/// `SILMARIL_CAS_TOKEN_ID`, as a prized workspace secret mounts them), the
/// prized secret file delivered to `~/.config/silmaril/cas.env` (then only
/// checks it), or stdin (one or more `NAME=VALUE` lines; an interactive TTY
/// gets a prompt on stderr, and input is not echoed back). Writes cas.env
/// atomically with mode 0600 (via a temp file in the same directory,
/// created 0600 before any bytes are written), preserving other non-secret
/// variables already in it. Then probes the bucket and reports
/// `# key works (HTTP 404 on a missing object)` or an error with the status.
/// Never prints any secret or part of one.
fn login(args: &LoginArgs) -> Result<()> {
    if args.check {
        return check_key(store::Config::load()?);
    }
    let path = store::credentials_path()
        .ok_or_else(|| miette!("cannot locate ~/.config: set HOME or XDG_CONFIG_HOME"))?;
    let vars = if let Some(from) = &args.from {
        let text = fs::read_to_string(from)
            .into_diagnostic()
            .wrap_err_with(|| format!("could not read {}", from.display()))?;
        parse_key_input(&text).wrap_err_with(|| format!("in {}", from.display()))?
    } else if let Some(vars) = key_from_env(&|name| std::env::var(name).ok()) {
        eprintln!("# using the key from the environment");
        vars
    } else if let Ok(text) = fs::read_to_string(&path)
        && has_creds(&store::parse_env_file(&text))
    {
        use std::os::unix::fs::PermissionsExt;
        eprintln!("# using the key already in {}", path.display());
        if let Ok(meta) = fs::metadata(&path)
            && meta.permissions().mode() & 0o077 != 0
        {
            eprintln!(
                "# WARNING: {} is accessible by other users; run chmod 600 on it",
                path.display()
            );
        }
        return check_key(store::Config::load()?);
    } else {
        parse_key_input(&read_key_from_stdin()?)?
    };
    store_key(&path, &vars)?;
    eprintln!("# wrote {} (mode 0600)", path.display());
    check_key(store::Config::load()?)
}

/// `trace-archive cas hash`: CID of each file's raw bytes, one per line.
fn hash(args: &HashArgs) -> Result<()> {
    let mut stdout = io::stdout().lock();
    for (_, bytes) in read_inputs(&args.files)? {
        writeln!(stdout, "{}", cid::Cid::of(&bytes)).into_diagnostic()?;
    }
    stdout.flush().into_diagnostic()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    /// A fresh, empty directory under the system temp dir.
    fn temp_dir(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("sil-cas-mod-test-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn fake_oauth() -> String {
        format!("sk-ant-oat01-{}", "A".repeat(40))
    }

    fn fake_key() -> String {
        format!("FAKEACCESSKEYID000000000000000:{}", "f".repeat(64))
    }

    #[test]
    fn human_sizes() {
        assert_eq!(human_size(0), "0 B");
        assert_eq!(human_size(999), "999 B");
        assert_eq!(human_size(1000), "1.0 KB");
        assert_eq!(human_size(1500), "1.5 KB");
        assert_eq!(human_size(999_949), "999.9 KB");
        assert_eq!(human_size(999_999), "1.0 MB");
        assert_eq!(human_size(12_345_678), "12.3 MB");
        assert_eq!(human_size(3_200_000_000), "3.2 GB");
        assert_eq!(human_size(5_000_000_000_000), "5000.0 GB");
    }

    #[test]
    fn put_bytes_dry_run_scrubs() {
        let scrubber = scrub::Scrubber::new(Vec::new());
        let secret = fake_oauth();
        let data = format!("{{\"token\":\"{secret}\",\"again\":\"{secret}\"}}\n");
        let (outcome, out) = put_bytes(&scrubber, None, data.as_bytes(), false).unwrap();
        assert_eq!(outcome.status, "dry-run");
        let text = String::from_utf8(out.clone()).unwrap();
        assert!(!text.contains(&secret), "{text}");
        assert!(text.contains("[REDACTED:claude-oauth#1]"), "{text}");
        assert_eq!(outcome.cid, cid::Cid::of(&out));
        assert_eq!(outcome.bytes, out.len() as u64);
        assert_eq!(outcome.report.instances, 2);
        assert_eq!(outcome.report.unique, 1);
    }

    #[test]
    fn put_bytes_no_scrub_keeps_bytes_but_reports() {
        let scrubber = scrub::Scrubber::new(Vec::new());
        let data = format!("x {} y", fake_oauth());
        let (outcome, out) = put_bytes(&scrubber, None, data.as_bytes(), true).unwrap();
        assert_eq!(out, data.as_bytes());
        assert_eq!(outcome.cid, cid::Cid::of(data.as_bytes()));
        assert_eq!(outcome.report.instances, 1);
        assert_eq!(outcome.status, "dry-run");
    }

    #[test]
    fn put_bytes_clean_input_unchanged() {
        let scrubber = scrub::Scrubber::new(Vec::new());
        let (outcome, out) = put_bytes(&scrubber, None, b"nothing secret here\n", false).unwrap();
        assert_eq!(out, b"nothing secret here\n");
        assert_eq!(outcome.report.instances, 0);
        assert_eq!(outcome.cid, cid::Cid::of(b"nothing secret here\n"));
    }

    fn report_with_one() -> scrub::Report {
        let scrubber = scrub::Scrubber::new(Vec::new());
        scrubber.scan(fake_oauth().as_bytes())
    }

    #[test]
    fn confirm_scrub_refuses_without_tty() {
        let err = confirm("f.jsonl", &report_with_one(), || {
            Err(io::Error::new(io::ErrorKind::NotFound, "no tty"))
        })
        .unwrap_err();
        let msg = format!("{err:?}");
        assert!(msg.contains("--no-scrub"), "{msg}");
        assert!(msg.contains("--confirm-scrub"), "{msg}");
    }

    /// A fake terminal: answers from `input`, prompt captured in a shared buffer.
    #[derive(Clone, Default)]
    struct Sink(std::rc::Rc<std::cell::RefCell<Vec<u8>>>);
    impl Write for Sink {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.0.borrow_mut().extend_from_slice(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn ask(input: &'static str) -> (Choice, String) {
        let sink = Sink::default();
        let out = sink.clone();
        let choice = confirm("f.jsonl", &report_with_one(), move || {
            Ok((
                Box::new(io::Cursor::new(input.as_bytes())) as Box<dyn BufRead>,
                Box::new(out) as Box<dyn Write>,
            ))
        })
        .unwrap();
        let prompt = String::from_utf8(sink.0.borrow().clone()).unwrap();
        (choice, prompt)
    }

    #[test]
    fn confirm_scrub_answers() {
        assert_eq!(ask("\n").0, Choice::Scrub);
        assert_eq!(ask("").0, Choice::Scrub);
        assert_eq!(ask("u\n").0, Choice::AsIs);
        assert_eq!(ask("K\n").0, Choice::Skip);
        let (choice, prompt) = ask("what\nskip\n");
        assert_eq!(choice, Choice::Skip);
        assert_eq!(
            prompt.matches("[s]crub / [u]pload as-is / s[k]ip").count(),
            2
        );
        assert!(prompt.contains("f.jsonl"));
        assert!(!prompt.contains(&fake_oauth()), "{prompt}");
    }

    #[test]
    fn parse_key_input_forms() {
        let bare = parse_key_input(&format!("\n{}\n", fake_key())).unwrap();
        assert_eq!(bare["SILMARIL_CAS_KEY"], fake_key());
        assert_eq!(bare.len(), 1);

        let lines = parse_key_input(&format!(
            "# comment\nexport SILMARIL_CAS_KEY=\"{}\"\nSILMARIL_CAS_BUCKET=b2\nOTHER_TOKEN=zzz\n",
            fake_key()
        ))
        .unwrap();
        assert_eq!(lines["SILMARIL_CAS_KEY"], fake_key());
        assert_eq!(lines["SILMARIL_CAS_BUCKET"], "b2");
        assert!(!lines.contains_key("OTHER_TOKEN"));

        let token = parse_key_input(&format!(
            "SILMARIL_CAS_API_TOKEN=cfat_{}\nSILMARIL_CAS_TOKEN_ID=TOKID\n",
            "A".repeat(40)
        ))
        .unwrap();
        assert_eq!(token.len(), 2);

        let secret = "Z".repeat(40);
        let err =
            parse_key_input(&format!("SILMARIL_CAS_SECRET_ACCESS_KEY={secret}\n")).unwrap_err();
        assert!(!format!("{err:?}").contains(&secret));
        assert!(parse_key_input("").is_err());
        assert!(parse_key_input("nocolon\n").is_err());
    }

    #[test]
    fn key_from_environment() {
        let key = fake_key();
        let env_key = |name: &str| (name == "SILMARIL_CAS_KEY").then(|| key.clone());
        assert_eq!(key_from_env(&env_key).unwrap()["SILMARIL_CAS_KEY"], key);
        let token = format!("cfat_{}", "A".repeat(40));
        let env_token = |name: &str| match name {
            "SILMARIL_CAS_API_TOKEN" => Some(token.clone()),
            "SILMARIL_CAS_TOKEN_ID" => Some("TOKID".to_owned()),
            _ => None,
        };
        let vars = key_from_env(&env_token).unwrap();
        assert_eq!(vars["SILMARIL_CAS_TOKEN_ID"], "TOKID");
        let only_token = |name: &str| (name == "SILMARIL_CAS_API_TOKEN").then(|| token.clone());
        assert!(key_from_env(&only_token).is_none());
        assert!(key_from_env(&|_| None).is_none());
    }

    #[test]
    fn merge_preserves_other_variables() {
        let existing = "# my settings\nSILMARIL_CAS_ENDPOINT=https://e.example\n\
                        SILMARIL_CAS_ACCESS_KEY_ID=OLDID\nexport SILMARIL_CAS_SECRET_ACCESS_KEY=old\n\
                        SILMARIL_CAS_KEY=OLD:KEY\nSILMARIL_CAS_REGION=weur\n";
        let mut new = BTreeMap::new();
        new.insert("SILMARIL_CAS_KEY".to_owned(), fake_key());
        new.insert("SILMARIL_CAS_REGION".to_owned(), "auto".to_owned());
        let merged = merge_env_file(existing, &new);
        let vars = store::parse_env_file(&merged);
        assert_eq!(vars["SILMARIL_CAS_ENDPOINT"], "https://e.example");
        assert_eq!(vars["SILMARIL_CAS_KEY"], fake_key());
        assert_eq!(vars["SILMARIL_CAS_REGION"], "auto");
        assert!(!vars.contains_key("SILMARIL_CAS_ACCESS_KEY_ID"));
        assert!(!vars.contains_key("SILMARIL_CAS_SECRET_ACCESS_KEY"));
        assert!(merged.starts_with("# my settings\n"));
        assert!(!merged.contains("OLD:KEY"));
        assert_eq!(merged.matches("SILMARIL_CAS_REGION=").count(), 1);

        let fresh = merge_env_file("", &new);
        assert!(fresh.starts_with("# trace-archive cas"));
        assert!(has_creds(&store::parse_env_file(&fresh)));
    }

    #[test]
    fn login_writes_cas_env_0600_under_temp_xdg() {
        let home = temp_dir("login-xdg");
        let xdg = home.join("xdg");
        let env = |name: &str| match name {
            "XDG_CONFIG_HOME" => Some(xdg.clone().into_os_string()),
            "HOME" => Some(home.clone().into_os_string()),
            _ => None,
        };
        let path = store::credentials_path_from(&env).unwrap();
        assert_eq!(path, xdg.join("silmaril/cas.env"));

        let vars = parse_key_input(&fake_key()).unwrap();
        store_key(&path, &vars).unwrap();
        let mode = fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        let text = fs::read_to_string(&path).unwrap();
        assert!(text.contains(&format!("SILMARIL_CAS_KEY={}", fake_key())));

        // A second login replaces the key, keeps other variables and stays
        // 0600 even if the file had been loosened; no temp files remain.
        fs::write(&path, format!("{text}SILMARIL_CAS_BUCKET=keepme\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
        let new_key = format!("NEWFAKEID:{}", "e".repeat(64));
        store_key(&path, &parse_key_input(&new_key).unwrap()).unwrap();
        let mode = fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        let vars = store::parse_env_file(&fs::read_to_string(&path).unwrap());
        assert_eq!(vars["SILMARIL_CAS_KEY"], new_key);
        assert_eq!(vars["SILMARIL_CAS_BUCKET"], "keepme");
        let leftovers: Vec<_> = fs::read_dir(path.parent().unwrap())
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(leftovers, [std::ffi::OsString::from("cas.env")]);

        // The stored file is what Config reads.
        let config = store::Config::from_vars(&|_| None, &vars, "credentials file");
        assert_eq!(config.creds.unwrap().access_key_id, "NEWFAKEID");
        assert_eq!(config.bucket, "keepme");
        fs::remove_dir_all(&home).unwrap();
    }

    #[test]
    fn login_under_temp_home_without_xdg() {
        let home = temp_dir("login-home");
        let env = |name: &str| (name == "HOME").then(|| home.clone().into_os_string());
        let path = store::credentials_path_from(&env).unwrap();
        assert_eq!(path, home.join(".config/silmaril/cas.env"));
        store_key(&path, &parse_key_input(&fake_key()).unwrap()).unwrap();
        assert!(has_creds(&store::parse_env_file(
            &fs::read_to_string(&path).unwrap()
        )));
        fs::remove_dir_all(&home).unwrap();
    }

    #[test]
    fn get_helpers() {
        let dir = temp_dir("get");
        let bytes = b"synthetic object";
        let cid = cid::Cid::of(bytes);
        assert!(matches_cid(&cid, bytes));
        assert!(!matches_cid(&cid, b"other bytes"));
        let target = dir.join(cid.to_string());
        write_atomic(&target, bytes).unwrap();
        assert_eq!(fs::read(&target).unwrap(), bytes);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn read_cids_from_arguments() {
        let cid = cid::Cid::of(b"abc");
        let got = read_cids(&[cid.to_string(), cid.hex()]).unwrap();
        assert_eq!(got, [cid, cid]);
        let err = read_cids(&["Qmnotacid".to_owned()]).unwrap_err();
        assert!(err.to_string().contains("Qmnotacid"));
    }

    #[test]
    fn explicit_secrets_file_must_exist() {
        let config = store::Config::from_vars(&|_| None, &BTreeMap::new(), "f");
        let dir = tempfile::tempdir().unwrap();
        let missing = dir.path().join("missing.env");
        let err = build_scrubber(&[missing], &config).err().unwrap();
        assert_eq!(err.to_string(), "could not read --secrets-file #1");
    }

    /// Regression: an API token given only in the environment was not a
    /// known value (only its derived R2 secret was), so a legacy token with
    /// no `cfat_` prefix leaked.
    #[test]
    fn env_api_token_is_a_known_value() {
        let token = format!("FAKETOKEN{}", "T".repeat(31));
        let id = "FAKETOKENID0000000000000000000000".to_owned();
        let env = |name: &str| match name {
            "SILMARIL_CAS_API_TOKEN" => Some(token.clone()),
            "SILMARIL_CAS_TOKEN_ID" => Some(id.clone()),
            "PATH" => Some("/usr/bin:/bin:/usr/local/bin/long".to_owned()),
            _ => None,
        };
        let known = known_from_process_env(&env);
        let kinds: Vec<(&str, &str)> = known
            .iter()
            .map(|k| (k.kind.as_str(), k.value.as_str()))
            .collect();
        assert!(kinds.contains(&("cloudflare-token", token.as_str())));
        assert!(kinds.iter().any(|(_, v)| *v == id));
        assert!(!kinds.iter().any(|(_, v)| v.contains("/usr/bin")));
        let scrubber = scrub::Scrubber::new(known);
        let (out, _) = scrubber.scrub(format!("export X={token}\n").as_bytes());
        let out = String::from_utf8(out).unwrap();
        assert_eq!(out, "export X=[REDACTED:cloudflare-token#1]\n");
    }
}

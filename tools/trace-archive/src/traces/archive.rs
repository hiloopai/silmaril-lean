//! A named trace archive backed by immutable CAS records and per-writer S3 logs.

mod projection;

use crate::cas::{self, scrub::Scrubber, store};
use clap::{Args as ClapArgs, Subcommand};
use covalence_cas_kv::KvCas;
use covalence_cas_prolly::Map;
use covalence_cas_trait::Cas;
use covalence_kv_s3::{AwsOptions, S3Kv, S3Location};
use covalence_kv_trait::Kv;
use covalence_lib_cid::{Bdasl, Cid, Codec, HashFn};
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::Read;
use std::path::PathBuf;
use std::sync::Arc;

use projection::{Entry, Projection, record_id};

type RecordCid = Cid<Bdasl>;
type Fields = BTreeMap<String, Value>;
const ROOT_LIMIT: usize = 64 * 1024;
const RECORD_LIMIT: usize = 8 * 1024 * 1024;
const SEGMENT_TYPE: &str = "vc.cov.traces.logSegment";
const ROOT_TYPE: &str = "vc.cov.traces.root";

#[derive(ClapArgs)]
pub(super) struct Args {
    /// Object bucket explicitly allocated to this archive.
    #[arg(long)]
    bucket: String,
    /// Archive name within the bucket.
    #[arg(long)]
    name: String,
    /// AWS profile for the publisher, compactor, or reader.
    #[arg(long)]
    profile: Option<String>,
    /// Additional credential files whose values should be scrubbed.
    #[arg(long, global = true)]
    secrets_file: Vec<PathBuf>,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Stage a DRISL task, image, workflow or run record and print its CID.
    PutRecord { file: PathBuf },
    /// Publish an immutable segment of existing records and ingested snapshots.
    Append {
        #[arg(long)]
        writer: String,
        #[arg(long)]
        seq: i64,
        /// Identify an ingested legacy snapshot as TRACE_ID=CID.
        #[arg(long)]
        trace: Vec<String>,
        #[arg(long)]
        record: Vec<RecordCid>,
    },
    /// Fold published segments into a Prolly checkpoint under a conditional root.
    Compact {
        #[arg(long)]
        epoch: i64,
    },
    /// Advance the compactor epoch without changing the retained cut.
    Fence {
        #[arg(long)]
        epoch: i64,
    },
    /// Replace the local SQLite projection with a consistent replay.
    Rebuild {
        #[arg(long)]
        db: PathBuf,
        /// Recover using retained segments alone, even if the root is unavailable.
        #[arg(long)]
        full: bool,
    },
}

pub(super) fn run(args: Args) -> Result<()> {
    component(&args.name)?;
    let scrubber = Arc::new(cas::build_scrubber(
        &args.secrets_file,
        &store::Config::load_for_scrub(),
    )?);
    check_archive_identity(&scrubber, &args.name)?;
    let location = S3Location::new(&args.bucket, "").into_diagnostic()?;
    let options = AwsOptions {
        profile: args.profile,
        ..AwsOptions::default()
    };
    let s3 = Arc::new(S3Kv::from_aws(location, &options).into_diagnostic()?);
    let archive = Archive {
        cas: Arc::new(KvCas::new(s3.clone())),
        s3,
        name: args.name,
    };
    match args.command {
        Command::PutRecord { file } => {
            let mut data = Vec::new();
            File::open(&file)
                .into_diagnostic()?
                .take(RECORD_LIMIT as u64 + 1)
                .read_to_end(&mut data)
                .into_diagnostic()?;
            println!("{}", archive.put_record(&data, &scrubber)?);
        }
        Command::Append {
            writer,
            seq,
            trace,
            record,
        } => {
            let mut entries = record
                .into_iter()
                .map(Entry::Record)
                .collect::<BTreeSet<_>>();
            for input in trace {
                let (name, cid) = input
                    .split_once('=')
                    .ok_or_else(|| miette!("expected TRACE_ID=CID"))?;
                entries.insert(Entry::Trace(
                    identity(name)?.to_owned(),
                    cid.parse().into_diagnostic()?,
                ));
            }
            println!("{}", archive.append(&writer, seq, &entries, &scrubber)?);
        }
        Command::Compact { epoch } => println!("{}", archive.compact(epoch, &scrubber)?),
        Command::Fence { epoch } => println!("{}", archive.fence(epoch, &scrubber)?),
        Command::Rebuild { db, full } => {
            let root = if full {
                None
            } else {
                archive.root()?.map(|(root, _)| root)
            };
            let (state, cut) = archive.replay(root.as_ref())?;
            check_cut(&cut, &scrubber)?;
            state.write_db(&archive, &db, &scrubber)?;
        }
    }
    Ok(())
}

struct Archive {
    s3: Arc<S3Kv>,
    cas: Arc<dyn Cas>,
    name: String,
}

type Cut = BTreeMap<String, (i64, RecordCid)>;

struct Root {
    seq: i64,
    epoch: i64,
    cid: RecordCid,
    table: RecordCid,
    cut: Cut,
}

pub(super) struct Prepared {
    cid: RecordCid,
    bytes: Vec<u8>,
    expected: Option<String>,
}

impl Archive {
    fn put_record(&self, data: &[u8], scrubber: &Scrubber) -> Result<RecordCid> {
        let record = scrub_record(data, scrubber)?;
        self.put_bytes(record.encode().into_diagnostic()?)
    }

    #[cfg(test)]
    fn put(&self, value: &Value) -> Result<RecordCid> {
        self.put_bytes(value.encode().into_diagnostic()?)
    }

    fn put_bytes(&self, bytes: Vec<u8>) -> Result<RecordCid> {
        if bytes.len() > RECORD_LIMIT {
            bail!("archive record exceeds {RECORD_LIMIT} bytes");
        }
        let cid = Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, &bytes);
        self.cas.put(bytes.into()).into_diagnostic()?;
        Ok(cid)
    }

    fn get(&self, cid: RecordCid) -> Result<Value> {
        drisl(cid)?;
        let bytes = self
            .cas
            .get(&cid.into())
            .into_diagnostic()?
            .ok_or_else(|| miette!("missing archive record {cid}"))?;
        decode(&bytes, RECORD_LIMIT).wrap_err_with(|| format!("reading {cid}"))
    }

    fn log_prefix(&self) -> String {
        format!("logs/{}/", self.name)
    }

    fn log_key(&self, writer: &str, seq: i64) -> String {
        format!("{}{writer}/{seq:019}", self.log_prefix())
    }

    fn log_link(&self, key: &str) -> Result<RecordCid> {
        let bytes = self
            .s3
            .read_versioned(key.as_bytes(), 128)
            .into_diagnostic()?
            .ok_or_else(|| miette!("missing log key {key}"))?
            .0;
        let cid: RecordCid = std::str::from_utf8(&bytes)
            .into_diagnostic()?
            .parse()
            .into_diagnostic()?;
        if cid.to_string().as_bytes() != bytes.as_ref() {
            bail!("noncanonical log CID at {key}");
        }
        drisl(cid)
    }

    fn append(
        &self,
        writer: &str,
        seq: i64,
        entries: &BTreeSet<Entry>,
        scrubber: &Scrubber,
    ) -> Result<RecordCid> {
        check_archive_identity(scrubber, writer)?;
        component(writer)?;
        if seq < 1 || entries.is_empty() {
            bail!("a segment needs a positive sequence and entries");
        }
        let previous = if seq == 1 {
            Value::Null
        } else {
            Value::Link(self.log_link(&self.log_key(writer, seq - 1))?)
        };
        for entry in entries {
            if let Entry::Trace(name, _) = entry {
                check_archive_identity(scrubber, name)?;
            }
            entry.check(self)?;
        }
        let data = object(
            SEGMENT_TYPE,
            [
                ("archive", Value::String(self.name.clone())),
                ("writer", Value::String(writer.into())),
                ("seq", Value::Integer(seq)),
                ("prev", previous),
                (
                    "entries",
                    Value::List(entries.iter().map(Entry::value).collect()),
                ),
            ],
        );
        let bytes = data.encode().into_diagnostic()?;
        check_archive_bytes(scrubber, &bytes)?;
        let key = self.log_key(writer, seq);
        check_archive_identity(scrubber, &key)?;
        let cid = Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, &bytes);
        let pointer = cid.to_string();
        check_archive_bytes(scrubber, pointer.as_bytes())?;
        self.put_bytes(bytes)?;
        if !self
            .s3
            .put_new(key.as_bytes(), pointer.into())
            .into_diagnostic()?
            && self.log_link(&key)? != cid
        {
            bail!("sequence {seq} for writer {writer} already contains another segment");
        }
        Ok(cid)
    }

    fn root_key(&self) -> String {
        format!("roots/{}", self.name)
    }

    fn root(&self) -> Result<Option<(Root, String)>> {
        let Some((bytes, etag)) = self
            .s3
            .read_versioned(self.root_key().as_bytes(), ROOT_LIMIT as u64)
            .into_diagnostic()?
        else {
            return Ok(None);
        };
        let cid = Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, &bytes);
        let root = decode(&bytes, ROOT_LIMIT)?;
        let root = typed(&root, ROOT_TYPE)?;
        if text(root, "archive")? != self.name {
            bail!("root belongs to another archive");
        }
        let seq = integer(root, "seq")?;
        let epoch = integer(root, "epoch")?;
        let previous = optional_link(root, "prev")?;
        if seq < 1 || epoch < 1 || (seq == 1) != previous.is_none() {
            bail!("invalid root sequence");
        }
        let table = link(root, "table")?;
        let cut = fields(field(root, "cut")?)?
            .iter()
            .map(|(writer, value)| {
                component(writer)?;
                let pair = fields(value)?;
                let seq = integer(pair, "seq")?;
                if seq < 1 {
                    bail!("invalid root watermark for {writer}");
                }
                Ok((writer.clone(), (seq, link(pair, "segment")?)))
            })
            .collect::<Result<_>>()?;
        Ok(Some((
            Root {
                seq,
                epoch,
                cid,
                table,
                cut,
            },
            etag,
        )))
    }

    fn compact(&self, epoch: i64, scrubber: &Arc<Scrubber>) -> Result<RecordCid> {
        let root = self.root()?;
        match self.prepare(root.as_ref(), epoch, scrubber)? {
            Some(prepared) => self.commit(prepared),
            None => Ok(root.expect("unchanged cut has a root").0.cid),
        }
    }

    fn prepare(
        &self,
        root: Option<&(Root, String)>,
        epoch: i64,
        scrubber: &Arc<Scrubber>,
    ) -> Result<Option<Prepared>> {
        let current = root.map(|(root, _)| root);
        check_epoch(current, epoch)?;
        let (state, cut) = self.replay(current)?;
        if current.is_some_and(|root| root.cut == cut) {
            return Ok(None);
        }
        check_cut(&cut, scrubber)?;
        check_archive_identity(scrubber, &self.root_key())?;
        state.check_identities(scrubber)?;
        state.resolve(self)?;
        let table = state.checkpoint(self.cas.clone(), scrubber)?;
        Ok(Some(self.stage(root, epoch, cut, table, scrubber)?))
    }

    fn fence(&self, epoch: i64, scrubber: &Scrubber) -> Result<RecordCid> {
        let root = self
            .root()?
            .ok_or_else(|| miette!("cannot fence an uninitialized archive"))?;
        check_epoch(Some(&root.0), epoch)?;
        check_cut(&root.0.cut, scrubber)?;
        check_archive_identity(scrubber, &self.root_key())?;
        let next = epoch
            .checked_add(1)
            .ok_or_else(|| miette!("compactor epoch exhausted"))?;
        self.commit(self.stage(
            Some(&root),
            next,
            root.0.cut.clone(),
            root.0.table,
            scrubber,
        )?)
    }

    fn stage(
        &self,
        root: Option<&(Root, String)>,
        epoch: i64,
        cut: Cut,
        table: RecordCid,
        scrubber: &Scrubber,
    ) -> Result<Prepared> {
        let current = root.map(|(root, _)| root);
        let seq = current
            .map_or(0, |root| root.seq)
            .checked_add(1)
            .ok_or_else(|| miette!("archive root sequence exhausted"))?;
        let prev = current.map_or(Value::Null, |root| Value::Link(root.cid));
        let cut = cut
            .into_iter()
            .map(|(writer, (seq, cid))| {
                (
                    writer,
                    Value::Map(BTreeMap::from([
                        ("seq".into(), Value::Integer(seq)),
                        ("segment".into(), Value::Link(cid)),
                    ])),
                )
            })
            .collect();
        let value = object(
            ROOT_TYPE,
            [
                ("archive", Value::String(self.name.clone())),
                ("seq", Value::Integer(seq)),
                ("epoch", Value::Integer(epoch)),
                ("prev", prev),
                ("table", Value::Link(table)),
                ("cut", Value::Map(cut)),
            ],
        );
        let bytes = value.encode().into_diagnostic()?;
        if bytes.len() > ROOT_LIMIT {
            bail!("archive root exceeds {ROOT_LIMIT} bytes");
        }
        check_archive_bytes(scrubber, &bytes)?;
        let cid = self.put_bytes(bytes.clone())?;
        Ok(Prepared {
            cid,
            bytes,
            expected: root.map(|(_, etag)| etag.clone()),
        })
    }

    fn commit(
        &self,
        Prepared {
            cid,
            bytes,
            expected,
        }: Prepared,
    ) -> Result<RecordCid> {
        let key = self.root_key();
        let installed = match expected {
            Some(etag) => self
                .s3
                .replace_versioned(key.as_bytes(), bytes.into(), &etag)
                .into_diagnostic()?,
            None => self
                .s3
                .put_new(key.as_bytes(), bytes.into())
                .into_diagnostic()?,
        };
        if !installed {
            let current = self.root()?.map(|(root, _)| root.cid);
            if current != Some(cid) {
                bail!("archive root changed during compaction");
            }
        }
        Ok(cid)
    }

    fn replay(&self, root: Option<&Root>) -> Result<(Projection, Cut)> {
        let (mut state, mut cut) = match root {
            Some(root) => (
                Projection::from_checkpoint(Map::open(self.cas.clone(), root.table))?,
                root.cut.clone(),
            ),
            None => (Projection::default(), Cut::new()),
        };
        let logs = self.logs()?;
        for (writer, seq) in logs {
            let prior = cut.get(&writer).copied();
            if prior.is_some_and(|(old, _)| seq <= old) {
                continue;
            }
            if prior.map_or(Some(1), |(old, _)| old.checked_add(1)) != Some(seq) {
                bail!("log gap before {writer}/{seq}");
            }
            let cid = self.log_link(&self.log_key(&writer, seq))?;
            let segment = self.get(cid)?;
            let fields = typed(&segment, SEGMENT_TYPE)?;
            if text(fields, "archive")? != self.name
                || text(fields, "writer")? != writer
                || integer(fields, "seq")? != seq
                || optional_link(fields, "prev")? != prior.map(|(_, cid)| cid)
            {
                bail!("log segment does not match its position: {writer}/{seq}");
            }
            for value in list(fields, "entries")? {
                state.add(&writer, Entry::parse(value)?);
            }
            cut.insert(writer, (seq, cid));
        }
        Ok((state, cut))
    }

    fn logs(&self) -> Result<BTreeSet<(String, i64)>> {
        let prefix = self.log_prefix();
        let mut keys = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut token = None;
        loop {
            let page = self.s3.list(&prefix, token.as_deref()).into_diagnostic()?;
            for object in page.objects {
                let (writer, sequence) = object
                    .key
                    .strip_prefix(&prefix)
                    .and_then(|key| key.split_once('/'))
                    .ok_or_else(|| miette!("invalid archive log key"))?;
                component(writer)?;
                let seq: i64 = sequence.parse().into_diagnostic()?;
                if seq < 1
                    || object.key != self.log_key(writer, seq)
                    || !keys.insert((writer.into(), seq))
                {
                    bail!("invalid or repeated archive log key");
                }
            }
            let Some(next) = page.next else {
                break;
            };
            if !seen.insert(next.clone()) {
                bail!("archive listing repeated a continuation token");
            }
            token = Some(next);
        }
        Ok(keys)
    }
}

fn check_epoch(root: Option<&Root>, epoch: i64) -> Result<()> {
    let current = root.map_or(1, |root| root.epoch);
    if current != epoch {
        bail!("compactor epoch {epoch} is stale, current epoch is {current}");
    }
    Ok(())
}

fn component(value: &str) -> Result<()> {
    if value.is_empty()
        || value.len() > 128
        || !value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        bail!("invalid archive or writer name");
    }
    Ok(())
}

fn identity(value: &str) -> Result<&str> {
    if value.is_empty() || value.len() > 1024 || value.chars().any(char::is_control) {
        bail!("invalid record identity");
    }
    Ok(value)
}

fn check_archive_identity(scrubber: &Scrubber, identity: &str) -> Result<()> {
    if scrubber.scan(identity.as_bytes()).instances > 0 {
        bail!("archive identity contains restricted metadata");
    }
    Ok(())
}

fn check_cut(cut: &Cut, scrubber: &Scrubber) -> Result<()> {
    for writer in cut.keys() {
        check_archive_identity(scrubber, writer)?;
    }
    Ok(())
}

fn check_archive_bytes(scrubber: &Scrubber, bytes: &[u8]) -> Result<()> {
    if scrubber.scan(bytes).instances > 0 {
        bail!("archive object contains restricted metadata");
    }
    Ok(())
}

/// Scrub individual values so changed string lengths are encoded correctly and
/// links retain their typed meaning. Validate before letting the CAS hash it.
fn scrub_record(data: &[u8], scrubber: &Scrubber) -> Result<Value> {
    let record = decode(data, RECORD_LIMIT).map_err(|_| miette!("invalid archive record"))?;
    let map = fields(&record)?;
    for key in ["$type", "id"] {
        check_archive_identity(scrubber, text(map, key)?)?;
    }
    let record = scrub_value(record, scrubber)?;
    record_id(&record).map_err(|_| miette!("invalid archive record fields"))?;
    if scrubber.scan(&record.encode().into_diagnostic()?).instances > 0 {
        bail!("archive record contains restricted metadata after scrubbing");
    }
    Ok(record)
}

fn scrub_value(value: Value, scrubber: &Scrubber) -> Result<Value> {
    let scrub_text =
        |text: &str| String::from_utf8(scrubber.scrub(text.as_bytes()).0).into_diagnostic();
    Ok(match value {
        Value::String(text) => Value::String(scrub_text(&text)?),
        Value::Bytes(bytes) => Value::Bytes(scrubber.scrub(&bytes).0.into()),
        Value::List(values) => Value::List(
            values
                .into_iter()
                .map(|value| scrub_value(value, scrubber))
                .collect::<Result<_>>()?,
        ),
        Value::Map(map) => {
            let mut scrubbed = BTreeMap::new();
            for (key, mut value) in map {
                if super::is_original_source_digest(&key) {
                    continue;
                }
                // Harbor's manifest stores an original digest beside each file path.
                if key == "files"
                    && let Value::List(entries) = &mut value
                {
                    for entry in entries {
                        if let Value::Map(file) = entry
                            && matches!(file.get("path"), Some(Value::String(_)))
                        {
                            file.remove("sha256");
                        }
                    }
                }
                if scrubbed
                    .insert(scrub_text(&key)?, scrub_value(value, scrubber)?)
                    .is_some()
                {
                    bail!("archive record has duplicate keys after scrubbing");
                }
            }
            Value::Map(scrubbed)
        }
        other => other,
    })
}

fn decode(bytes: &[u8], limit: usize) -> Result<Value> {
    if bytes.len() > limit {
        bail!("archive object exceeds {limit} bytes");
    }
    Value::decode(bytes).into_diagnostic()
}

fn object<const N: usize>(kind: &str, entries: [(&str, Value); N]) -> Value {
    Value::Map(
        entries
            .into_iter()
            .chain([("$type", Value::String(kind.into()))])
            .map(|(key, value)| (key.to_owned(), value))
            .collect(),
    )
}

fn fields(value: &Value) -> Result<&Fields> {
    match value {
        Value::Map(map) => Ok(map),
        _ => bail!("expected a DRISL map"),
    }
}

fn typed<'a>(value: &'a Value, kind: &str) -> Result<&'a Fields> {
    let map = fields(value)?;
    if text(map, "$type")? != kind {
        bail!("expected record type {kind}");
    }
    Ok(map)
}

fn field<'a>(map: &'a Fields, key: &str) -> Result<&'a Value> {
    map.get(key).ok_or_else(|| miette!("missing {key} field"))
}

fn text<'a>(map: &'a Fields, key: &str) -> Result<&'a str> {
    match field(map, key)? {
        Value::String(s) => Ok(s),
        _ => bail!("expected text in {key}"),
    }
}
fn integer(map: &Fields, key: &str) -> Result<i64> {
    match field(map, key)? {
        Value::Integer(n) => Ok(*n),
        _ => bail!("expected integer in {key}"),
    }
}
fn drisl(cid: RecordCid) -> Result<RecordCid> {
    if cid.codec() != Codec::Drisl.code() || cid.hash() != HashFn::Blake3.code() {
        bail!("expected a BLAKE3 DRISL CID");
    }
    Ok(cid)
}
fn link(map: &Fields, key: &str) -> Result<RecordCid> {
    match field(map, key)? {
        Value::Link(cid) => Ok(*cid),
        _ => bail!("expected link in {key}"),
    }
}
fn optional_link(map: &Fields, key: &str) -> Result<Option<RecordCid>> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Link(cid)) => Ok(Some(*cid)),
        _ => bail!("expected optional link in {key}"),
    }
}
fn list<'a>(map: &'a Fields, key: &str) -> Result<&'a [Value]> {
    match field(map, key)? {
        Value::List(values) => Ok(values),
        _ => bail!("expected list in {key}"),
    }
}

#[cfg(test)]
pub(super) mod tests;

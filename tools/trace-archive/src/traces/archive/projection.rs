use super::{
    Archive, RecordCid, Value, check_archive_identity, drisl, field, fields, identity, link, list,
    optional_link, scrub_record, text, typed,
};
use crate::cas::scrub::Scrubber;
use covalence_cas_prolly::Map;
use covalence_cas_trait::{AsyncGet, AsyncPut, Cas, CasFuture, Error, Get, Put, ready};
use covalence_lib_cid::{Cid, Codec, HashFn};
use covalence_lib_data::Bytes;
use miette::{IntoDiagnostic, Result, bail, miette};
use rusqlite::{Connection, params};
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::Path;
use std::sync::Arc;

const TASK: &str = "vc.cov.traces.taskVersion";
const IMAGE: &str = "vc.cov.traces.image";
const WORKFLOW: &str = "vc.cov.traces.workflow";
const RUN: &str = "vc.cov.traces.run";

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Entry {
    Record(RecordCid),
    Trace(String, RecordCid),
}

impl Entry {
    pub(super) fn value(&self) -> Value {
        match self {
            Self::Record(cid) => Value::Link(*cid),
            Self::Trace(name, cid) => {
                Value::List(vec![Value::String(name.clone()), Value::Link(*cid)])
            }
        }
    }

    pub(super) fn parse(value: &Value) -> Result<Self> {
        match value {
            Value::Link(cid) => Ok(Self::Record(drisl(*cid)?)),
            Value::List(items) => match items.as_slice() {
                [Value::String(name), Value::Link(cid)] => {
                    Ok(Self::Trace(identity(name)?.into(), drisl(*cid)?))
                }
                _ => bail!("invalid trace publication"),
            },
            _ => bail!("invalid archive entry"),
        }
    }

    pub(super) fn check(&self, archive: &Archive) -> Result<()> {
        match self {
            Self::Record(cid) => {
                record_id(&archive.get(*cid)?)?;
            }
            Self::Trace(_, cid) => {
                previous(archive, *cid)?;
            }
        }
        Ok(())
    }
}

pub(super) fn record_id(record: &Value) -> Result<(&str, &str)> {
    let map = fields(record)?;
    let kind = text(map, "$type")?;
    let id = identity(text(map, "id")?)?;
    match kind {
        TASK => {
            identity(text(map, "task")?)?;
            let source = fields(field(map, "source")?)?;
            for key in ["repo", "commit", "path"] {
                identity(text(source, key)?)?;
            }
            drisl(link(map, "tree")?)?;
        }
        IMAGE => {
            let mut blobs = vec![link(map, "manifest")?, link(map, "config")?];
            blobs.extend(links(list(map, "layers")?)?);
            for cid in blobs {
                if cid.codec() != Codec::Raw.code() || cid.hash() != HashFn::Sha256.code() {
                    bail!("image record requires raw OCI SHA-256 links");
                }
            }
        }
        WORKFLOW => {
            identity(text(map, "session")?)?;
            link(map, "journal")?;
        }
        RUN => {
            drisl(link(map, "task")?)?;
            drisl(link(map, "image")?)?;
            if links(list(map, "traces")?)?.is_empty() {
                bail!("run requires at least one trace");
            }
            let launcher = fields(field(map, "launchedBy")?)?;
            identity(text(launcher, "session")?)?;
            drisl(link(launcher, "workflow")?)?;
        }
        _ => bail!("unsupported archive record type"),
    }
    Ok((kind, id))
}

fn links(values: &[Value]) -> Result<Vec<RecordCid>> {
    values
        .iter()
        .map(|entry| match entry {
            Value::Link(cid) => Ok(*cid),
            _ => bail!("expected a list of archive links"),
        })
        .collect()
}

fn previous(archive: &Archive, cid: RecordCid) -> Result<Option<RecordCid>> {
    let record = archive.get(cid)?;
    let snapshot = typed(&record, crate::traces::snapshot::TYPE)?;
    // Legacy snapshots carry a BLAKE3 DRISL parent and a flat file list.
    list(snapshot, "files")?;
    optional_link(snapshot, "prev")?.map(drisl).transpose()
}

#[derive(Default)]
pub(super) struct Projection {
    records: BTreeSet<RecordCid>,
    traces: BTreeMap<String, BTreeMap<String, BTreeSet<RecordCid>>>,
}

impl Projection {
    #[cfg(test)]
    pub(super) fn writers(&self) -> BTreeSet<String> {
        self.traces
            .values()
            .flat_map(|writers| writers.keys().cloned())
            .collect()
    }

    pub(super) fn add(&mut self, writer: &str, entry: Entry) {
        match entry {
            Entry::Record(cid) => {
                self.records.insert(cid);
            }
            Entry::Trace(name, cid) => {
                self.traces
                    .entry(name)
                    .or_default()
                    .entry(writer.into())
                    .or_default()
                    .insert(cid);
            }
        }
    }

    pub(super) fn check_identities(&self, scrubber: &Scrubber) -> Result<()> {
        for (trace, writers) in &self.traces {
            check_archive_identity(scrubber, trace)?;
            for writer in writers.keys() {
                check_archive_identity(scrubber, writer)?;
            }
        }
        Ok(())
    }

    pub(super) fn checkpoint(
        &self,
        cas: Arc<dyn Cas>,
        scrubber: &Arc<Scrubber>,
    ) -> Result<RecordCid> {
        let mut entries = BTreeMap::new();
        for cid in &self.records {
            entries.insert(format!("record\0{cid}"), Value::Link(*cid));
        }
        for (trace, writers) in &self.traces {
            for (writer, snapshots) in writers {
                for cid in snapshots {
                    entries.insert(
                        format!("trace\0{trace}\0{writer}\0{cid}"),
                        Value::Link(*cid),
                    );
                }
            }
        }
        let entries = entries.into_iter().map(|(key, value)| (key.into(), value));
        let cas = Arc::new(CheckpointCas {
            cas,
            scrubber: scrubber.clone(),
        });
        Ok(Map::build(cas, entries).into_diagnostic()?.root())
    }

    pub(super) fn from_checkpoint(map: Map) -> Result<Self> {
        let mut state = Self::default();
        for entry in map.range(..).into_diagnostic()? {
            let (key, value) = entry.into_diagnostic()?;
            let key = std::str::from_utf8(&key).into_diagnostic()?;
            let Value::Link(cid) = value else {
                bail!("expected a checkpoint record link");
            };
            drisl(cid)?;
            let key: Vec<_> = key.split('\0').collect();
            match key.as_slice() {
                ["record", digest] if *digest == cid.to_string() => {
                    state.add("", Entry::Record(cid))
                }
                ["trace", trace, writer, digest] if *digest == cid.to_string() => {
                    super::component(writer)?;
                    state.add(writer, Entry::Trace(identity(trace)?.into(), cid));
                }
                _ => bail!("invalid trace checkpoint key"),
            }
        }
        Ok(state)
    }

    pub(super) fn resolve(&self, archive: &Archive) -> Result<Catalogue> {
        let mut catalogue = Catalogue::default();
        let mut parents = BTreeMap::new();
        let mut trace_names: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for (trace, writers) in &self.traces {
            let mut all = BTreeSet::new();
            for (writer, records) in writers {
                all.extend(records);
                for cid in frontier(archive, records, &mut parents)? {
                    catalogue
                        .writer_heads
                        .push((trace.clone(), writer.clone(), cid));
                }
            }
            for &cid in &all {
                trace_names.entry(cid).or_default().insert(trace);
            }
            for cid in frontier(archive, &all, &mut parents)? {
                catalogue.trace_heads.push((trace.clone(), cid));
            }
        }
        let mut records = BTreeMap::new();
        for cid in &self.records {
            let record = archive.get(*cid)?;
            let (kind, id) = record_id(&record)?;
            catalogue.records.push((
                *cid,
                kind.into(),
                id.into(),
                record.encode().into_diagnostic()?,
            ));
            records.insert(*cid, record);
        }
        for (cid, record) in &records {
            let (kind, id) = record_id(record)?;
            if kind != RUN {
                continue;
            }
            let run = fields(record)?;
            let task_cid = link(run, "task")?;
            let task = retained(&records, task_cid, TASK)?;
            let image_cid = link(run, "image")?;
            let image = retained(&records, image_cid, IMAGE)?;
            let launcher = fields(field(run, "launchedBy")?)?;
            let workflow_cid = link(launcher, "workflow")?;
            let workflow = retained(&records, workflow_cid, WORKFLOW)?;
            let session = text(launcher, "session")?;
            if text(workflow, "session")? != session {
                bail!("launcher session does not match its workflow");
            }
            for trace_cid in links(list(run, "traces")?)?
                .into_iter()
                .collect::<BTreeSet<_>>()
            {
                let names = trace_names
                    .get(&trace_cid)
                    .ok_or_else(|| miette!("run refers to an unpublished trace {trace_cid}"))?;
                for trace in names {
                    catalogue.lineage.push(Lineage {
                        task: text(task, "task")?.into(),
                        task_cid,
                        tree: link(task, "tree")?,
                        run: id.into(),
                        run_cid: *cid,
                        image: text(image, "id")?.into(),
                        image_cid,
                        manifest: link(image, "manifest")?,
                        trace: (*trace).clone(),
                        trace_cid,
                        session: session.into(),
                        workflow: text(workflow, "id")?.into(),
                        workflow_cid,
                    });
                }
            }
        }
        Ok(catalogue)
    }

    pub(super) fn write_db(
        &self,
        archive: &Archive,
        path: &Path,
        scrubber: &Scrubber,
    ) -> Result<()> {
        self.check_identities(scrubber)?;
        let data = self.resolve(archive)?;
        for (cid, _, _, bytes) in &data.records {
            // A redacted copy would no longer denote the bytes named by the retained CID.
            let scrubbed =
                scrub_record(bytes, scrubber).and_then(|record| record.encode().into_diagnostic());
            if !scrubbed.is_ok_and(|scrubbed| scrubbed == *bytes) {
                bail!("retained archive record does not satisfy the scrub policy");
            }
            if RecordCid::of(Codec::Drisl, HashFn::Blake3, bytes) != *cid {
                bail!("retained archive record does not match its CID");
            }
        }
        let parent = path
            .parent()
            .filter(|path| !path.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let file = tempfile::NamedTempFile::new_in(parent).into_diagnostic()?;
        let mut conn = Connection::open(file.path()).into_diagnostic()?;
        let tx = conn.transaction().into_diagnostic()?;
        tx.execute_batch("CREATE TABLE records (cid TEXT PRIMARY KEY, kind TEXT, id TEXT, drisl BLOB);
          CREATE TABLE trace_heads (trace TEXT, cid TEXT, PRIMARY KEY(trace,cid));
          CREATE TABLE writer_heads (trace TEXT, writer TEXT, cid TEXT, PRIMARY KEY(trace,writer,cid));
          CREATE TABLE run_lineage (task TEXT, task_version TEXT, task_tree TEXT, run TEXT, run_cid TEXT,
            image TEXT, image_cid TEXT, image_manifest TEXT, trace TEXT, trace_cid TEXT, launcher_session TEXT,
            launcher_workflow TEXT, launcher_workflow_cid TEXT, PRIMARY KEY(run_cid,trace_cid,trace));").into_diagnostic()?;
        for (cid, kind, id, bytes) in data.records {
            tx.execute(
                "INSERT INTO records VALUES (?1,?2,?3,?4)",
                params![cid.to_string(), kind, id, bytes],
            )
            .into_diagnostic()?;
        }
        for (trace, cid) in data.trace_heads {
            tx.execute(
                "INSERT INTO trace_heads VALUES (?1,?2)",
                params![trace, cid.to_string()],
            )
            .into_diagnostic()?;
        }
        for (trace, writer, cid) in data.writer_heads {
            tx.execute(
                "INSERT INTO writer_heads VALUES (?1,?2,?3)",
                params![trace, writer, cid.to_string()],
            )
            .into_diagnostic()?;
        }
        for row in data.lineage {
            tx.execute(
                "INSERT INTO run_lineage VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12,?13)",
                params![
                    row.task,
                    row.task_cid.to_string(),
                    row.tree.to_string(),
                    row.run,
                    row.run_cid.to_string(),
                    row.image,
                    row.image_cid.to_string(),
                    row.manifest.to_string(),
                    row.trace,
                    row.trace_cid.to_string(),
                    row.session,
                    row.workflow,
                    row.workflow_cid.to_string()
                ],
            )
            .into_diagnostic()?;
        }
        tx.commit().into_diagnostic()?;
        drop(conn);
        file.as_file().sync_all().into_diagnostic()?;
        file.persist(path).into_diagnostic()?;
        Ok(())
    }
}

// Map exposes a CAS writer for its encoded nodes, including internal branches.
struct CheckpointCas {
    cas: Arc<dyn Cas>,
    scrubber: Arc<Scrubber>,
}

impl Get for CheckpointCas {
    fn get_unchecked(&self, key: &Cid) -> std::result::Result<Option<Bytes>, Error> {
        self.cas.get(key)
    }
}

impl AsyncGet for CheckpointCas {
    fn aget_unchecked<'a>(&'a self, key: &'a Cid) -> CasFuture<'a, Option<Bytes>> {
        self.cas.aget(key)
    }
}

impl Put for CheckpointCas {
    fn put(&self, bytes: Bytes) -> std::result::Result<Cid, Error> {
        if self.scrubber.scan(&bytes).instances > 0 {
            return Err(Error::Io {
                source: io::Error::other("archive checkpoint contains restricted metadata"),
            });
        }
        self.cas.put(bytes)
    }
}

impl AsyncPut for CheckpointCas {
    fn aput(&self, bytes: Bytes) -> CasFuture<'_, Cid> {
        ready(self.put(bytes))
    }
}

impl Cas for CheckpointCas {}

fn retained<'a>(
    records: &'a BTreeMap<RecordCid, Value>,
    cid: RecordCid,
    kind: &str,
) -> Result<&'a super::Fields> {
    typed(
        records
            .get(&cid)
            .ok_or_else(|| miette!("missing retained {kind} {cid}"))?,
        kind,
    )
}

fn frontier(
    archive: &Archive,
    records: &BTreeSet<RecordCid>,
    parents: &mut BTreeMap<RecordCid, Option<RecordCid>>,
) -> Result<BTreeSet<RecordCid>> {
    let mut heads = records.clone();
    let mut visited = BTreeSet::new();
    for cid in records {
        let mut current = *cid;
        while visited.insert(current) {
            let prev = match parents.entry(current) {
                std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    *entry.insert(previous(archive, current)?)
                }
            };
            let Some(prev) = prev else {
                break;
            };
            heads.remove(&prev);
            current = prev;
        }
    }
    Ok(heads)
}

#[derive(Default)]
pub(super) struct Catalogue {
    records: Vec<(RecordCid, String, String, Vec<u8>)>,
    trace_heads: Vec<(String, RecordCid)>,
    writer_heads: Vec<(String, String, RecordCid)>,
    lineage: Vec<Lineage>,
}

struct Lineage {
    task: String,
    task_cid: RecordCid,
    tree: RecordCid,
    run: String,
    run_cid: RecordCid,
    image: String,
    image_cid: RecordCid,
    manifest: RecordCid,
    trace: String,
    trace_cid: RecordCid,
    session: String,
    workflow: String,
    workflow_cid: RecordCid,
}

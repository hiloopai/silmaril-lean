use super::*;
use crate::traces::snapshot::{self, Entry as FileEntry, ScrubTotals, Trace};
use rusqlite::Connection;
use std::path::Path;

pub(crate) struct Fixture {
    archive: Archive,
    scrubber: Arc<Scrubber>,
    snapshots: BTreeMap<u8, RecordCid>,
}

impl Fixture {
    pub(crate) fn from_env(name: &str) -> Option<Self> {
        let Ok(bucket) = std::env::var("SIL_TRACE_ARCHIVE_TEST_BUCKET") else {
            return None;
        };
        assert!(bucket.starts_with("w6-trace-test-"));
        assert!(
            std::env::var("AWS_ENDPOINT_URL")
                .unwrap()
                .strip_prefix("http://127.0.0.1:")
                .is_some_and(|port| port.parse::<u16>().is_ok())
        );
        let s3 = Arc::new(
            S3Kv::from_aws(
                S3Location::new(&bucket, "").unwrap(),
                &AwsOptions::default(),
            )
            .unwrap(),
        );
        Some(Self {
            archive: Archive {
                cas: Arc::new(KvCas::new(s3.clone())),
                s3,
                name: name.into(),
            },
            scrubber: Arc::new(Scrubber::new(vec![])),
            snapshots: BTreeMap::new(),
        })
    }

    pub(crate) fn retain(
        &mut self,
        trace: &Trace,
        head: u8,
        prev: Option<u8>,
        files: &[FileEntry],
    ) {
        let files: Vec<_> = files
            .iter()
            .map(|entry| {
                let bytes = vec![entry.blob.digest[0]; entry.size as usize];
                let mut entry = entry.clone();
                entry.blob = crate::cas::cid::Cid::of(&bytes);
                self.archive.cas.put(bytes.into()).unwrap();
                entry
            })
            .collect();
        let prev = prev.map(|parent| {
            crate::cas::cid::Cid::parse(&self.snapshots[&parent].to_string()).unwrap()
        });
        let value = snapshot::record(
            trace,
            "fixture",
            "fixture",
            &files,
            &ScrubTotals::default(),
            prev,
            "2026-10-02T00:00:00Z",
        );
        let bytes = crate::cas::dagcbor::encode(&value);
        let (legacy, _) = crate::cas::dagcbor::encode_with_cid(&value);
        let cid = self.archive.put(&Value::decode(&bytes).unwrap()).unwrap();
        assert_eq!(legacy.to_string(), cid.to_string());
        self.snapshots.insert(head, cid);
    }

    pub(crate) fn publish(&self, writer: &str, seq: i64, traces: &[(&str, u8)]) -> RecordCid {
        let entries = traces
            .iter()
            .map(|(name, head)| Entry::Trace((*name).into(), self.snapshots[head]))
            .collect();
        self.archive
            .append(writer, seq, &entries, &self.scrubber)
            .unwrap()
    }

    pub(crate) fn compact(&self) -> RecordCid {
        self.archive.compact(1, &self.scrubber).unwrap()
    }

    pub(crate) fn expect_heads(&self, expected: &[(&str, &str, u8)]) {
        let root = self.archive.root().unwrap().unwrap().0;
        let (checkpoint, _) = self.archive.replay(Some(&root)).unwrap();
        let (full, _) = self.archive.replay(None).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("catalogue.sqlite");
        let expected: BTreeSet<_> = expected
            .iter()
            .map(|(trace, writer, oid)| {
                (
                    trace.to_string(),
                    writer.to_string(),
                    self.snapshots[oid].to_string(),
                )
            })
            .collect();
        for (mode, state) in [
            ("checkpoint and tail", checkpoint),
            ("retained segments alone", full),
        ] {
            state.write_db(&self.archive, &db, &self.scrubber).unwrap();
            let conn = Connection::open(&db).unwrap();
            let mut query = conn
                .prepare("SELECT trace, writer, cid FROM writer_heads")
                .unwrap();
            let rows = query
                .query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
                .unwrap()
                .collect::<rusqlite::Result<BTreeSet<(String, String, String)>>>()
                .unwrap();
            assert_eq!(rows, expected);
            drop(query);
            drop(conn);
            std::fs::remove_file(&db).unwrap();
            println!("{mode}: {rows:?}");
        }
    }

    fn run_with_policy(&self, policy: &Path, command: Command) -> Result<()> {
        run(Args {
            bucket: std::env::var("SIL_TRACE_ARCHIVE_TEST_BUCKET").unwrap(),
            name: self.archive.name.clone(),
            profile: None,
            secrets_file: vec![policy.to_path_buf()],
            command,
        })
    }

    fn root_revision(&self) -> (RecordCid, String) {
        let (root, etag) = self.archive.root().unwrap().unwrap();
        (root.cid, etag)
    }
}

#[test]
fn rebuild_lineage_and_fence_stale_compactor() {
    let Some(mut fixture) = Fixture::from_env("w6-lineage") else {
        return;
    };
    let trace = Trace {
        kind: "claude-session",
        harness: "claude-code",
        session_id: Some("fixture-session".into()),
        ..Trace::default()
    };
    let file = |id| FileEntry {
        rel: "environment/transcript.jsonl".into(),
        role: "main",
        mtime: None,
        blob: crate::cas::cid::Cid {
            codec: crate::cas::cid::Codec::Raw,
            digest: [id; 32],
        },
        size: 12,
    };
    fixture.retain(&trace, 1, None, &[file(1)]);
    fixture.retain(&trace, 2, Some(1), &[file(2)]);
    fixture.retain(&trace, 3, Some(1), &[file(3)]);
    let archive = &fixture.archive;
    let root0 = fixture.compact();
    let common = fixture.publish("left", 1, &[("claude:fixture-session", 1)]);
    assert_eq!(
        common,
        fixture.publish("left", 1, &[("claude:fixture-session", 1)])
    );
    let wrong = Entry::Trace("claude:fixture-session".into(), fixture.snapshots[&2]);
    assert!(
        archive
            .append("left", 1, &BTreeSet::from([wrong]), &fixture.scrubber)
            .unwrap_err()
            .to_string()
            .contains("another segment")
    );
    assert!(
        archive
            .append(
                "left",
                3,
                &BTreeSet::from([Entry::Record(fixture.snapshots[&2])]),
                &fixture.scrubber,
            )
            .is_err()
    );
    let current = archive.root().unwrap().unwrap();
    let stale = archive
        .prepare(Some(&current), 1, &fixture.scrubber)
        .unwrap()
        .unwrap();
    let root1 = archive.fence(1, &fixture.scrubber).unwrap();
    assert_ne!(root0, root1);
    assert!(
        archive
            .commit(stale)
            .unwrap_err()
            .to_string()
            .contains("root changed")
    );
    assert!(
        archive
            .compact(1, &fixture.scrubber)
            .unwrap_err()
            .to_string()
            .contains("epoch 1 is stale")
    );
    let root2 = archive.compact(2, &fixture.scrubber).unwrap();
    assert_eq!(archive.compact(2, &fixture.scrubber).unwrap(), root2);

    fixture.publish("left", 2, &[("claude:fixture-session", 2)]);
    fixture.publish("right", 1, &[("claude:fixture-session", 3)]);
    fixture.publish("alias", 1, &[("claude:fixture-session-copy", 2)]);
    let fixture_task = b"fixture task instructions";
    let profile = covalence_cas_vfs::Profile::CANDIDATE;
    let instruction = covalence_cas_vfs::Path::parse(b"instruction.md").unwrap();
    let task_tree = covalence_cas_vfs::Tree::empty(archive.cas.clone(), profile)
        .unwrap()
        .write(&instruction, fixture_task, false)
        .unwrap()
        .root();
    let config_bytes =
        br#"{"architecture":"amd64","os":"linux","rootfs":{"type":"layers","diff_ids":[]}}"#;
    let config = Cid::<Bdasl>::of(Codec::Raw, HashFn::Sha256, config_bytes);
    let manifest_bytes = format!(
        r#"{{"schemaVersion":2,"config":{{"mediaType":"application/vnd.oci.image.config.v1+json","digest":"sha256:{}","size":{}}},"layers":[]}}"#,
        data_encoding::HEXLOWER.encode(config.digest()),
        config_bytes.len()
    );
    let manifest = Cid::<Bdasl>::of(Codec::Raw, HashFn::Sha256, manifest_bytes.as_bytes());
    for (blob, bytes) in [
        (config, config_bytes.as_slice()),
        (manifest, manifest_bytes.as_bytes()),
    ] {
        let key = format!("sha256/{}", data_encoding::HEXLOWER.encode(blob.digest()));
        assert!(
            archive
                .s3
                .put_new(key.as_bytes(), bytes.to_vec().into())
                .unwrap()
        );
        let retained = archive.s3.get(key.as_bytes()).unwrap().unwrap();
        assert_eq!(retained.as_ref(), bytes);
    }
    let journal_bytes = b"fixture launcher journal";
    let journal = Cid::<Bdasl>::of(Codec::Raw, HashFn::Blake3, journal_bytes);
    archive.cas.put(journal_bytes.to_vec().into()).unwrap();
    let task = archive
        .put(&object(
            "vc.cov.traces.taskVersion",
            [
                ("id", Value::String("version-1".into())),
                ("task", Value::String("task:fixture/check".into())),
                ("tree", Value::Link(task_tree)),
                (
                    "source",
                    Value::Map(BTreeMap::from([
                        ("repo".into(), Value::String("fixture".into())),
                        ("commit".into(), Value::String("fixture-revision".into())),
                        ("path".into(), Value::String("check".into())),
                    ])),
                ),
            ],
        ))
        .unwrap();
    let image = archive
        .put(&object(
            "vc.cov.traces.image",
            [
                ("id", Value::String("fixture-image".into())),
                ("manifest", Value::Link(manifest)),
                ("config", Value::Link(config)),
                ("layers", Value::List(vec![])),
            ],
        ))
        .unwrap();
    let workflow = archive
        .put(&object(
            "vc.cov.traces.workflow",
            [
                ("id", Value::String("fixture-workflow".into())),
                ("session", Value::String("fixture-launcher".into())),
                ("journal", Value::Link(journal)),
            ],
        ))
        .unwrap();
    let run = archive
        .put(&object(
            "vc.cov.traces.run",
            [
                ("id", Value::String("harbor:fixture/run".into())),
                ("task", Value::Link(task)),
                ("image", Value::Link(image)),
                (
                    "traces",
                    Value::List(vec![
                        Value::Link(fixture.snapshots[&2]),
                        Value::Link(fixture.snapshots[&3]),
                    ]),
                ),
                (
                    "launchedBy",
                    Value::Map(BTreeMap::from([
                        ("session".into(), Value::String("fixture-launcher".into())),
                        ("workflow".into(), Value::Link(workflow)),
                    ])),
                ),
            ],
        ))
        .unwrap();
    archive
        .append(
            "left",
            3,
            &BTreeSet::from([
                Entry::Record(task),
                Entry::Record(image),
                Entry::Record(workflow),
                Entry::Record(run),
            ]),
            &fixture.scrubber,
        )
        .unwrap();
    let root3 = archive.compact(2, &fixture.scrubber).unwrap();
    assert_eq!(archive.compact(2, &fixture.scrubber).unwrap(), root3);
    let root = archive.root().unwrap().unwrap().0;
    let root_value = archive.get(root3).unwrap();
    assert_eq!(
        optional_link(fields(&root_value).unwrap(), "prev").unwrap(),
        Some(root2)
    );
    assert_eq!(
        root.cut
            .iter()
            .map(|(writer, (seq, _))| (writer.as_str(), *seq))
            .collect::<Vec<_>>(),
        vec![("alias", 1), ("left", 3), ("right", 1)]
    );
    println!("fence rejected an old ETag and epoch: {root0} -> {root1} -> {root2} -> {root3}");
    println!("checkpoint Prolly CID: {}", root.table);
    // Publish the copied trace from another writer after the checkpoint.
    fixture.publish("right", 2, &[("claude:fixture-session-copy", 2)]);
    fixture.expect_heads(&[
        ("claude:fixture-session", "left", 2),
        ("claude:fixture-session", "right", 3),
        ("claude:fixture-session-copy", "alias", 2),
        ("claude:fixture-session-copy", "right", 2),
    ]);

    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("catalogue.sqlite");
    for (mode, cut) in [
        ("checkpoint and tail", Some(&root)),
        ("retained segments alone", None),
    ] {
        let (state, _) = archive.replay(cut).unwrap();
        state.write_db(archive, &db, &fixture.scrubber).unwrap();
        let conn = Connection::open(&db).unwrap();
        let mut query = conn
            .prepare("SELECT * FROM run_lineage ORDER BY trace, trace_cid")
            .unwrap();
        let rows: Vec<Vec<String>> = query
            .query_map([], |row| (0..13).map(|column| row.get(column)).collect())
            .unwrap()
            .collect::<rusqlite::Result<_>>()
            .unwrap();
        let mut traces = [
            ("claude:fixture-session", fixture.snapshots[&2].to_string()),
            ("claude:fixture-session", fixture.snapshots[&3].to_string()),
            (
                "claude:fixture-session-copy",
                fixture.snapshots[&2].to_string(),
            ),
        ];
        traces.sort();
        let expected: Vec<_> = traces
            .iter()
            .map(|(trace, cid)| {
                vec![
                    "task:fixture/check".into(),
                    task.to_string(),
                    task_tree.to_string(),
                    "harbor:fixture/run".into(),
                    run.to_string(),
                    "fixture-image".into(),
                    image.to_string(),
                    manifest.to_string(),
                    (*trace).into(),
                    cid.clone(),
                    "fixture-launcher".into(),
                    "fixture-workflow".into(),
                    workflow.to_string(),
                ]
            })
            .collect();
        assert_eq!(rows, expected);
        let tree = covalence_cas_vfs::Tree::open(
            archive.cas.clone(),
            profile,
            rows[0][2].parse().unwrap(),
        );
        assert_eq!(tree.read(&instruction).unwrap().as_ref(), fixture_task);
        let image: RecordCid = rows[0][7].parse().unwrap();
        let key = format!("sha256/{}", data_encoding::HEXLOWER.encode(image.digest()));
        assert_eq!(
            archive.s3.get(key.as_bytes()).unwrap().unwrap().as_ref(),
            manifest_bytes.as_bytes()
        );
        assert_eq!(
            archive.cas.get(&journal.into()).unwrap().unwrap().as_ref(),
            journal_bytes
        );
        let mut heads = conn
            .prepare("SELECT trace, cid FROM trace_heads ORDER BY trace, cid")
            .unwrap();
        let head_rows = heads
            .query_map([], |row| Ok((row.get(0)?, row.get(1)?)))
            .unwrap()
            .collect::<rusqlite::Result<Vec<(String, String)>>>()
            .unwrap();
        assert_eq!(
            head_rows,
            traces.map(|(trace, cid)| (trace.to_string(), cid))
        );
        println!("{mode}: lineage {rows:?}");
        drop(heads);
        drop(query);
        drop(conn);
        std::fs::remove_file(&db).unwrap();
    }
}

#[test]
fn compact_rejects_trace_restricted_after_checkpoint() {
    let Some(mut fixture) = Fixture::from_env("w7-compact-policy-change") else {
        return;
    };
    let trace = "claude:fixture-restricted-trace-827";
    fixture.retain(
        &Trace {
            kind: "claude-session",
            harness: "claude-code",
            session_id: Some("fixture-session".into()),
            ..Trace::default()
        },
        1,
        None,
        &[],
    );
    fixture.publish("left", 1, &[(trace, 1)]);
    let policy = tempfile::NamedTempFile::new().unwrap();
    fixture
        .run_with_policy(policy.path(), Command::Compact { epoch: 1 })
        .unwrap();
    fixture.publish("right", 1, &[("claude:safe-tail", 1)]);
    let before = fixture.root_revision();

    std::fs::write(policy.path(), format!("TRACE_SCRUB_SECRET={trace}\n")).unwrap();
    let result = fixture.run_with_policy(policy.path(), Command::Compact { epoch: 1 });
    assert_restricted(result, trace);
    assert_eq!(fixture.root_revision(), before);
}

const RECORD_WRITER: &str = "fixture-restricted-record-writer-827";

fn publish_record_only_writer(fixture: &Fixture, policy: &Path) {
    let archive = &fixture.archive;
    let journal = b"fixture policy-change launcher journal";
    let cid = RecordCid::of(Codec::Raw, HashFn::Blake3, journal);
    archive.cas.put(journal.to_vec().into()).unwrap();
    let workflow = archive
        .put(&object(
            "vc.cov.traces.workflow",
            [
                ("id", Value::String("fixture-policy-workflow".into())),
                ("session", Value::String("fixture-session".into())),
                ("journal", Value::Link(cid)),
            ],
        ))
        .unwrap();
    fixture
        .run_with_policy(
            policy,
            Command::Append {
                writer: RECORD_WRITER.into(),
                seq: 1,
                trace: vec![],
                record: vec![workflow],
            },
        )
        .unwrap();
    fixture
        .run_with_policy(policy, Command::Compact { epoch: 1 })
        .unwrap();
    let root = archive.root().unwrap().unwrap().0;
    assert!(root.cut.contains_key(RECORD_WRITER));
    let (projection, _) = archive.replay(Some(&root)).unwrap();
    assert!(projection.writers().is_empty());
}

#[test]
fn fence_rejects_record_only_cut_writer_restricted_after_checkpoint() {
    let Some(fixture) = Fixture::from_env("w7-fence-policy-change") else {
        return;
    };
    let policy = tempfile::NamedTempFile::new().unwrap();
    publish_record_only_writer(&fixture, policy.path());
    let before = fixture.root_revision();

    std::fs::write(
        policy.path(),
        format!("TRACE_SCRUB_SECRET={RECORD_WRITER}\n"),
    )
    .unwrap();
    let result = fixture.run_with_policy(policy.path(), Command::Fence { epoch: 1 });
    assert_restricted(result, RECORD_WRITER);
    assert_eq!(fixture.root_revision(), before);
}

#[test]
fn rebuild_rejects_record_only_cut_writer_restricted_after_checkpoint() {
    let Some(fixture) = Fixture::from_env("w7-rebuild-policy-change") else {
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let policy = temp.path().join("policy.env");
    let db = temp.path().join("catalogue.sqlite");
    std::fs::write(&policy, "").unwrap();
    publish_record_only_writer(&fixture, &policy);
    let rebuild = |full| Command::Rebuild {
        db: db.clone(),
        full,
    };
    fixture.run_with_policy(&policy, rebuild(false)).unwrap();
    let catalogue = std::fs::read(&db).unwrap();
    let before = fixture.root_revision();

    std::fs::write(&policy, format!("TRACE_SCRUB_SECRET={RECORD_WRITER}\n")).unwrap();
    for full in [false, true] {
        let result = fixture.run_with_policy(&policy, rebuild(full));
        assert_restricted(result, RECORD_WRITER);
        assert_eq!(std::fs::read(&db).unwrap(), catalogue);
        assert_eq!(fixture.root_revision(), before);
    }
}

fn assert_restricted(result: Result<()>, value: &str) {
    let error = result.unwrap_err().to_string();
    assert!(error.contains("restricted"), "{error}");
    assert!(!error.contains(value));
}

#[test]
fn replay_generated_compaction_transitions() {
    let Some(path) = std::env::var_os("SIL_TRACE_ARCHIVE_MODEL") else {
        return;
    };
    let mut fixture =
        Fixture::from_env("w6-model").expect("isolated bucket required for model replay");
    for (session, variant) in [("left", 1), ("right", 2)] {
        let trace = Trace {
            kind: "claude-session",
            harness: "claude-code",
            session_id: Some(session.into()),
            ..Trace::default()
        };
        fixture.retain(&trace, variant, None, &[]);
    }
    let paths: Vec<_> = std::fs::read_dir(path)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    assert!(!paths.is_empty());
    let mut steps = 0;
    for (index, path) in paths.iter().enumerate() {
        let trace: serde_json::Value = serde_json::from_reader(File::open(path).unwrap()).unwrap();
        let states = trace["states"].as_array().unwrap();
        fixture.archive.name = format!("w6-model-{index}");
        let archive = &fixture.archive;
        archive.compact(1, &fixture.scrubber).unwrap();
        let mut prepared = BTreeMap::new();
        let actions = trace["#meta"]["actions"].as_array().unwrap();
        assert_eq!(actions.len() + 1, states.len());
        for (step, action) in states.iter().skip(1).zip(actions) {
            let state = &step["s"]["s"];
            let argument = state["arg"].as_str().unwrap();
            let epoch = model_number(state, "epoch");
            let operation = if action == "Done" {
                "done"
            } else {
                state["op"].as_str().unwrap()
            };
            match operation {
                "done" => {}
                "append" => {
                    fixture.publish(
                        argument,
                        1,
                        &[(argument, if argument == "left" { 1 } else { 2 })],
                    );
                }
                "prepare" => {
                    let current = archive.root().unwrap().unwrap();
                    let pending = archive
                        .prepare(Some(&current), epoch, &fixture.scrubber)
                        .unwrap()
                        .unwrap();
                    assert!(prepared.insert(argument, pending).is_none());
                }
                "commit" => {
                    let pending = prepared.remove(argument).unwrap();
                    let cid = pending.cid;
                    let result = archive.commit(pending);
                    if state["accepted"].as_bool().unwrap() {
                        assert_eq!(result.unwrap(), cid);
                    } else if let Ok(repeated) = result {
                        assert_eq!(repeated, archive.root().unwrap().unwrap().0.cid);
                    } else {
                        assert!(result.unwrap_err().to_string().contains("root changed"));
                    }
                }
                "fence" => {
                    archive.fence(epoch - 1, &fixture.scrubber).unwrap();
                }
                "drain" => {
                    archive.compact(epoch, &fixture.scrubber).unwrap();
                }
                other => panic!("unknown model action {other}"),
            }
            let (current, _) = archive.root().unwrap().unwrap();
            assert_eq!(current.seq, model_number(state, "generation"));
            assert_eq!(current.epoch, epoch);
            let checkpoint_cut = current.cut.keys().cloned().collect::<BTreeSet<_>>();
            assert_eq!(checkpoint_cut, model_set(state, "cut"));
            let folded =
                Projection::from_checkpoint(Map::open(archive.cas.clone(), current.table)).unwrap();
            assert_eq!(folded.writers(), model_set(state, "folded"));
            let (recovery, _) = archive.replay(Some(&current)).unwrap();
            assert_eq!(recovery.writers(), model_set(state, "logs"));
            steps += 1;
        }
    }
    println!(
        "S3 archive matches {} model traces and {steps} transitions",
        paths.len()
    );
}

fn model_number(state: &serde_json::Value, key: &str) -> i64 {
    state[key]["#bigint"].as_str().unwrap().parse().unwrap()
}

fn model_set(state: &serde_json::Value, key: &str) -> BTreeSet<String> {
    state[key]["#set"]
        .as_array()
        .unwrap()
        .iter()
        .map(|value| value.as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn archive_metadata_is_scrubbed_before_storage() {
    let secret = "w6-synthetic-known-secret-value";
    let scrubber = Scrubber::new(vec![crate::cas::scrub::Known {
        kind: "fixture".into(),
        value: secret.into(),
    }]);
    let journal = Cid::<Bdasl>::of(Codec::Raw, HashFn::Blake3, b"journal");
    let record = object(
        "vc.cov.traces.workflow",
        [
            ("id", Value::String("workflow:1".into())),
            ("session", Value::String("session:1".into())),
            ("journal", Value::Link(journal)),
            (
                "extra",
                Value::Map(BTreeMap::from([
                    (
                        secret.into(),
                        Value::List(vec![
                            Value::String(secret.into()),
                            Value::Bytes(Vec::from(secret.as_bytes()).into()),
                        ]),
                    ),
                    (
                        "source_sha256".into(),
                        Value::String("pre-scrub file digest".into()),
                    ),
                    (
                        "trace_manifest_sha256".into(),
                        Value::String("pre-scrub manifest digest".into()),
                    ),
                ])),
            ),
        ],
    );
    let original = record.encode().unwrap();
    let safe = scrub_record(&original, &scrubber).unwrap();
    let safe_fields = fields(&safe).unwrap();
    assert_eq!(safe_fields["journal"], Value::Link(journal));
    assert_eq!(safe_fields["session"], Value::String("session:1".into()));
    let marker = "[REDACTED:fixture#1]";
    let extras = fields(&safe_fields["extra"]).unwrap();
    assert_eq!(extras.len(), 1);
    assert_eq!(
        extras[marker],
        Value::List(vec![
            Value::String(marker.into()),
            Value::Bytes(Vec::from(marker.as_bytes()).into()),
        ])
    );
    assert_eq!(scrubber.scan(&safe.encode().unwrap()).instances, 0);
    assert_ne!(safe.encode().unwrap(), original);

    let malformed = object(secret, [("id", Value::String("id".into()))]);
    let error = scrub_record(&malformed.encode().unwrap(), &scrubber).unwrap_err();
    assert!(!format!("{error:?}").contains(secret));

    if let Some(fixture) = Fixture::from_env("w6-record-scrub") {
        let original_cid = Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, &original);
        let cid = fixture.archive.put_record(&original, &scrubber).unwrap();
        assert_ne!(cid, original_cid);
        assert_eq!(fixture.archive.get(cid).unwrap(), safe);
        assert!(fixture.archive.get(original_cid).is_err());
    }
}

#[test]
fn archive_scrubs_harbor_file_digests_and_preserves_task_and_oci_digests() {
    let original_file = b"original Harbor trace input";
    let original_digest = Cid::<Bdasl>::of(Codec::Raw, HashFn::Sha256, original_file);
    let original_hex = data_encoding::HEXLOWER.encode(original_digest.digest());
    let task_digest = Cid::<Bdasl>::of(Codec::Raw, HashFn::Sha256, b"task fixture");
    let task_hex = Value::String(data_encoding::HEXLOWER.encode(task_digest.digest()));
    let oci = Cid::<Bdasl>::of(Codec::Raw, HashFn::Sha256, b"OCI fixture");
    let file = BTreeMap::from([
        ("path".into(), Value::String("agent.log".into())),
        ("bytes".into(), Value::Integer(original_file.len() as i64)),
    ]);
    let mut original_entry = file.clone();
    original_entry.insert("sha256".into(), Value::String(original_hex.clone()));
    let harbor = Value::Map(BTreeMap::from([
        ("taskSha256".into(), task_hex.clone()),
        ("task_sha256".into(), task_hex.clone()),
        (
            "traceManifest".into(),
            Value::Map(BTreeMap::from([(
                "files".into(),
                Value::List(vec![Value::Map(original_entry)]),
            )])),
        ),
    ]));
    let record = object(
        "vc.cov.traces.image",
        [
            ("id", Value::String("fixture-image".into())),
            ("manifest", Value::Link(oci)),
            ("config", Value::Link(oci)),
            ("layers", Value::List(Vec::new())),
            (
                "extra",
                Value::List(vec![
                    harbor,
                    Value::Map(BTreeMap::from([("sha256".into(), task_hex.clone())])),
                ]),
            ),
        ],
    );
    let original = record.encode().unwrap();
    let scrubber = Scrubber::new(Vec::new());
    let safe = scrub_record(&original, &scrubber).unwrap();
    let safe_bytes = safe.encode().unwrap();
    assert!(
        !safe_bytes
            .windows(original_hex.len())
            .any(|w| w == original_hex.as_bytes())
    );
    assert_eq!(scrub_record(&safe_bytes, &scrubber).unwrap(), safe);

    let safe_record = fields(&safe).unwrap();
    assert_eq!(safe_record["manifest"], Value::Link(oci));
    assert_eq!(safe_record["config"], Value::Link(oci));
    let extra = list(safe_record, "extra").unwrap();
    let harbor = fields(&extra[0]).unwrap();
    assert_eq!(harbor["taskSha256"], task_hex);
    assert_eq!(harbor["task_sha256"], task_hex);
    assert_eq!(fields(&extra[1]).unwrap()["sha256"], task_hex);
    let manifest = fields(&harbor["traceManifest"]).unwrap();
    assert_eq!(list(manifest, "files").unwrap(), [Value::Map(file)]);

    if let Some(fixture) = Fixture::from_env("w7-harbor-file-digests") {
        let original_cid = Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, &original);
        let cid = fixture.archive.put_record(&original, &scrubber).unwrap();
        assert_ne!(cid, original_cid);
        assert_eq!(fixture.archive.get(cid).unwrap(), safe);
        assert!(fixture.archive.get(original_cid).is_err());
    }
}

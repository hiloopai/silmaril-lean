use super::*;

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn run(dir: &Path) -> String {
    let path = dir.join("project.sqlite");
    let meta = super::super::explore::database_meta(&path)
        .unwrap()
        .unwrap();
    generate(&path, dir, &meta, &ProjectMeta::default(), None).unwrap()
}

#[test]
fn project_snapshot_matches_sql_and_skips_missing_registries() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let db = Connection::open(root.join("project.sqlite")).unwrap();
    db.execute_batch(include_str!("../../../tests/project/ok/project.sql"))
        .unwrap();
    db.execute_batch("DROP TABLE ir_models; DROP TABLE answer_axioms; DROP TABLE findings; DROP TABLE expected_open").unwrap();
    let build = run(root);
    let boot = read(&root.join("data/bootstrap.json"));
    assert_eq!(boot["version"], 1);
    assert_eq!(boot["views"].as_object().unwrap().len(), 26);
    assert_eq!(boot["buildId"], build);
    assert_eq!(
        boot["projectMeta"]["schemaVersion"],
        "silmaril.project-db.v0.1"
    );
    for (id, entry) in boot["views"].as_object().unwrap() {
        let path = root.join("data/views").join(format!("{id}.json"));
        assert_eq!(path.exists(), entry["available"]);
        if path.is_file() {
            assert!(path.metadata().unwrap().len() <= MAX_VIEW as u64);
            let page = read(&path);
            assert_eq!(page["id"], id.as_str());
            assert_eq!(page["buildId"], build);
            assert_eq!(page["total"], entry["total"]);
            assert!(!page["rows"].as_array().unwrap().is_empty());
        }
    }
    assert_eq!(boot["views"]["ir"]["available"], false);
    let sql_total: i64 = db
        .query_row("SELECT count(*) FROM problems", [], |r| r.get(0))
        .unwrap();
    assert_eq!(boot["summary"]["problems"], sql_total);
    assert_eq!(boot["views"]["problems"]["total"], sql_total);
    assert_eq!(run(root), build);
}

#[test]
fn corpus_only_and_bounded_facets() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let db = Connection::open(root.join("project.sqlite")).unwrap();
    db.execute_batch("CREATE TABLE corpus_artifacts(id,project,version,target,optimization,stripping,name,sha256,metadata);
        WITH RECURSIVE n(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM n WHERE i<100)
        INSERT INTO corpus_artifacts SELECT i,'demo',1,'target-'||i,'O2','none','binary',i,'{}' FROM n;").unwrap();
    run(root);
    let b = read(&root.join("data/bootstrap.json"));
    assert_eq!(b["projectMeta"]["corpusOnly"], true);
    assert_eq!(b["views"]["summary"]["available"], false);
    let d = read(&root.join("data/views/corpus.json"));
    assert_eq!(d["total"], 100);
    assert_eq!(d["rows"].as_array().unwrap().len(), PAGE);
    assert_eq!(d["facets"]["target"].as_array().unwrap().len(), FACETS);
    assert_eq!(
        d["facets"]["project"][0],
        json!({"value":"demo","count":100})
    );
}

#[test]
fn sidecar_change_invalidates_the_entire_generation() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    Connection::open(root.join("project.sqlite"))
        .unwrap()
        .execute_batch("CREATE TABLE sample(name)")
        .unwrap();
    let initial = run(root);
    let wasm = root.join("wasm");
    fs::create_dir(&wasm).unwrap();
    fs::write(
        wasm.join("index.json"),
        br#"{"components":[{"slug":"example","size":9,"private":"omit"}],"modules":[]}"#,
    )
    .unwrap();
    let next = run(root);
    assert_ne!(initial, next);
    let d = read(&root.join("data/views/wasm.json"));
    assert_eq!(d["rows"][0], json!({"slug":"example","size":9}));
    assert_eq!(run(root), next);
}

#[cfg(unix)]
#[test]
fn refuses_symlinks_and_unowned_output_collisions() {
    let tmp = tempfile::tempdir().unwrap();
    let other = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let path = root.join("project.sqlite");
    Connection::open(&path)
        .unwrap()
        .execute_batch("CREATE TABLE sample(name)")
        .unwrap();
    let meta = super::super::explore::database_meta(&path)
        .unwrap()
        .unwrap();
    let build = || generate(&path, root, &meta, &ProjectMeta::default(), None);
    std::os::unix::fs::symlink(other.path(), root.join("data")).unwrap();
    assert!(build().is_err());
    assert_eq!(other.path().read_dir().unwrap().count(), 0);
    fs::remove_file(root.join("data")).unwrap();
    fs::create_dir(root.join("data")).unwrap();
    let collision = root.join("data/bootstrap.json");
    fs::write(&collision, "{}").unwrap();
    assert!(build().is_err());
    assert_eq!(fs::read_to_string(collision).unwrap(), "{}");
}

#[test]
fn rebuild_removes_stale_shards_and_preserves_neighbors() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let db = Connection::open(root.join("project.sqlite")).unwrap();
    db.execute_batch(
        "CREATE TABLE machines(name,n_states,n_labels,n_edges,deterministic,module);
        INSERT INTO machines VALUES('M',2,1,1,1,'Example')",
    )
    .unwrap();
    run(root);
    let old = root.join("data/views/machines.json");
    assert!(old.exists());
    fs::write(root.join("data/other.json"), "keep").unwrap();
    db.execute("DELETE FROM machines", []).unwrap();
    run(root);
    assert!(!old.exists());
    assert_eq!(
        fs::read_to_string(root.join("data/other.json")).unwrap(),
        "keep"
    );
}

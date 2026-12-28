use super::*;

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn run(dir: &Path) -> String {
    let path = dir.join("project.sqlite");
    for_page(&path, dir, &ProjectMeta::default(), None)
        .unwrap()
        .unwrap()
        .build_id
        .unwrap()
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
fn progress_looks_up_edges_by_parent_without_statistics() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("project.sqlite");
    Connection::open(&path)
        .unwrap()
        .execute_batch(include_str!("../../../tests/project/ok/project.sql"))
        .unwrap();
    let db = Db::open(&path).unwrap();
    assert!(!db.has("sqlite_stat1"));
    let plan = db
        .rows(&format!(
            "EXPLAIN QUERY PLAN {}",
            catalog::progress_sql(&db)
        ))
        .unwrap();
    let recursive_step = plan
        .iter()
        .find(|r| r["detail"] == "RECURSIVE STEP")
        .unwrap();
    assert!(
        plan.iter().any(|r| {
            r["parent"] == recursive_step["id"]
                && r["detail"]
                    .as_str()
                    .unwrap()
                    .contains("edges_parent (parent=?)")
        }),
        "{plan:?}"
    );
    let progress = catalog::view(
        &db,
        "progress",
        tmp.path(),
        &ProjectMeta::default(),
        &Value::Null,
    )
    .unwrap();
    assert!(
        progress
            .rows
            .iter()
            .any(|r| r["family"] == "ok.preds" && r["problems"] == 6)
    );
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

#[test]
fn rejects_trailing_json_beyond_the_first_buffer() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir(root.join("wast")).unwrap();
    let report = root.join("wast/report.json");
    let padding = " ".repeat(64 * 1024);
    let valid = format!(r#"{{"commands":[{{"id":1}}]}}{padding}"#);
    fs::write(&report, &valid).unwrap();
    assert_eq!(sidecars::view(root, "wast").unwrap().total, 1);
    fs::write(&report, format!("{valid}[]")).unwrap();
    assert!(sidecars::view(root, "wast").is_err());

    let shard = root.join("wast.json");
    let owned = json!({"version":1,"id":"wast","buildId":"a".repeat(64),"rows":[]});
    fs::write(&shard, format!("{owned}{padding}")).unwrap();
    assert!(owned_file(&shard, Some("wast")).unwrap());
    fs::write(&shard, format!("{owned}{padding}[]")).unwrap();
    assert!(validate_destination(&shard, Some("wast")).is_err());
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
    let build = || for_page(&path, root, &ProjectMeta::default(), None);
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

#[test]
fn wal_rows_are_not_in_the_published_main_file() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let path = root.join("project.sqlite");
    let db = Connection::open(&path).unwrap();
    db.execute_batch("PRAGMA journal_mode=WAL; CREATE TABLE machines(name,n_states,n_labels,n_edges,deterministic,module);
        PRAGMA wal_checkpoint(TRUNCATE); INSERT INTO machines VALUES ('wal-only',1,0,0,1,'M')").unwrap();
    let meta = for_page(&path, root, &ProjectMeta::default(), None)
        .unwrap()
        .unwrap();
    let boot = read(&root.join("data/bootstrap.json"));
    assert_eq!(boot["dbSha256"], meta.sha256);
    assert_eq!(boot["views"]["machines"]["total"], 0);
    assert_eq!(
        db.query_row("SELECT count(*) FROM machines", [], |r| r.get::<_, i64>(0))
            .unwrap(),
        1
    );
}

#[test]
fn incompatible_standalone_table_names_keep_the_sql_reader() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let path = root.join("project.sqlite");
    Connection::open(&path)
        .unwrap()
        .execute_batch("CREATE TABLE projects(unrelated INTEGER)")
        .unwrap();
    assert!(
        for_page(&path, root, &ProjectMeta::default(), None)
            .unwrap()
            .unwrap()
            .build_id
            .is_none()
    );
    assert!(!root.join("data/bootstrap.json").exists());
}

#[test]
fn family_series_deduplicates_shared_leaves_and_terminates_on_cycles() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("project.sqlite");
    Connection::open(&path).unwrap().execute_batch("
        CREATE TABLE projects(name,origin,root);
        INSERT INTO projects VALUES('test','local','all');
        CREATE TABLE edges(parent,child,kind,record_kind,pos);
        INSERT INTO edges(parent,child,kind,record_kind) VALUES('all','a','sub','children'),('a','b','sub','children'),
            ('b','a','sub','children'),('b','p','sub','children'),('a','p','sub','children');
        CREATE TABLE problems(name,kind,title,module,arity,expect);
        INSERT INTO problems(name,kind) VALUES('all','group'),('a','group'),('b','group'),('p','prop');
        CREATE TABLE summary(problem,summary,verdict);
        INSERT INTO summary VALUES('p','THM','holds');
    ").unwrap();
    run(tmp.path());
    let progress = read(&tmp.path().join("data/views/progress.json"));
    assert_eq!(
        progress["rows"],
        json!([{"family":"a","problems":1,"holds":1,"fails":0,"open":0}])
    );
    let summary = read(&tmp.path().join("data/bootstrap.json"))["summary"].clone();
    assert_eq!(summary["groups"], 3);
    assert_eq!(summary["activeProblems"], 1);
    assert_eq!(summary["holds"], 1);
}

#[test]
fn removing_the_database_cleans_only_generated_data() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let path = root.join("project.sqlite");
    Connection::open(&path)
        .unwrap()
        .execute_batch("CREATE TABLE t(name)")
        .unwrap();
    run(root);
    fs::write(root.join("data/views/other.json"), "keep").unwrap();
    fs::remove_file(&path).unwrap();
    assert!(
        for_page(&path, root, &ProjectMeta::default(), None)
            .unwrap()
            .is_none()
    );
    assert!(!root.join("data/bootstrap.json").exists());
    assert!(!root.join("data/views/sql.json").exists());
    assert_eq!(
        fs::read_to_string(root.join("data/views/other.json")).unwrap(),
        "keep"
    );
}

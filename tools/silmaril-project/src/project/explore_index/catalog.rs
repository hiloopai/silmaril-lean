//! Fixed projections for landing routes. Never select source text, blobs, canonical
//! machine encodings or per-function census records into the public landing pages.
use super::*;

pub(super) const VIEWS: &[(&str, &str, &str)] = &[
    ("summary", "Summary", "Project"),
    ("browse", "Browse", "Project"),
    ("progress", "Progress", "Project"),
    ("problems", "Problems", "Project"),
    ("graph", "Graph", "Project"),
    ("formal", "Formal", "Logic & models"),
    ("logics", "Logics", "Logic & models"),
    ("systems", "Systems", "Logic & models"),
    ("interpretations", "Interpretations", "Logic & models"),
    ("languages", "Languages", "Logic & models"),
    ("corpus", "Corpus", "Programs & binaries"),
    ("compiler", "Compiler", "Programs & binaries"),
    ("ir", "IR", "Programs & binaries"),
    ("c-artifacts", "C", "Programs & binaries"),
    ("elf", "ELF", "Programs & binaries"),
    ("wasm", "Wasm", "Programs & binaries"),
    ("containers", "Containers", "Programs & binaries"),
    ("component-tests", "Component tests", "Programs & binaries"),
    ("machines", "Machines", "Programs & binaries"),
    ("artifacts", "Artifacts", "Project data"),
    ("formats", "Formats", "Project data"),
    ("values", "Values", "Project data"),
    ("sql", "SQL", "Project data"),
    ("wast", "WAST", "More"),
    ("docs", "Docs", "Project"),
    ("schema", "Schema", "Project data"),
];

fn scalar(db: &Db, table: &str, expr: &str, fallback: &str) -> String {
    if db.has(table) {
        format!("({expr})")
    } else {
        fallback.to_owned()
    }
}

fn problem_select(db: &Db) -> String {
    let (summary, join) = if db.has("summary") {
        (
            "s.summary,s.verdict",
            "LEFT JOIN summary s ON s.problem=p.name",
        )
    } else {
        ("NULL AS summary,NULL AS verdict", "")
    };
    format!(
        "SELECT p.name,p.kind,p.title,p.module,p.arity,p.expect,{summary} FROM problems p {join}"
    )
}

pub(super) fn summary(db: &Db) -> Result<Value> {
    let deprecated = scalar(
        db,
        "deprecated_problems",
        "SELECT 1 FROM deprecated_problems d WHERE d.problem=p.name LIMIT 1",
        "NULL",
    );
    let finding = scalar(
        db,
        "findings",
        "SELECT classification FROM findings f WHERE f.problem=p.name",
        "NULL",
    );
    let expected_open = scalar(
        db,
        "expected_open",
        "SELECT reason FROM expected_open x WHERE x.problem=p.name",
        "NULL",
    );
    let established = scalar(
        db,
        "statuses",
        "SELECT group_concat(status,',') FROM (SELECT DISTINCT status FROM statuses st WHERE st.problem=p.name ORDER BY status)",
        "NULL",
    );
    let props = problem_select(db);
    // Group equivalent inputs to the shared StatusSemantics function. Retaining the stored
    // codes matters: several simultaneous codes, arity and an expectation affect the badge.
    let groups=db.optional_rows("problems",&format!("SELECT coalesce(summary,'OPN') AS summary,coalesce(verdict,'unknown') AS verdict,
        arity IS 0 AS closed,expect,{established} AS established,{deprecated} AS deprecated,{finding} AS finding,
        {expected_open} IS NOT NULL AS expected_open,count(*) AS count FROM ({props}) p
        WHERE kind!='group' GROUP BY 1,2,3,4,5,6,7,8 ORDER BY 1,2,3,4,5,6,7,8"))?;
    let mut active = 0;
    let mut holds = 0;
    let mut fails = 0;
    let mut deprecated_count = 0;
    for row in &groups {
        let n = row["count"].as_u64().unwrap_or(0);
        if !row["deprecated"].is_null() {
            deprecated_count += n;
            continue;
        }
        active += n;
        match row["verdict"].as_str() {
            Some("holds") => holds += n,
            Some("fails") => fails += n,
            _ => (),
        }
    }
    let total = db.table_count("problems")?;
    Ok(json!({
        "problems": total,"activeProblems":active,"groups":total-active-deprecated_count,"deprecated":deprecated_count,
        "holds":holds,"fails":fails,"open":active-holds-fails,"answers":db.table_count("answers")?,"artifacts":db.table_count("artifacts")?,
        "objectsByKind":db.optional_rows("objects","SELECT kind,count(*) AS count FROM objects GROUP BY kind ORDER BY kind")?,
        "edgesByKind":db.optional_rows("edges","SELECT kind,count(*) AS count FROM edges GROUP BY kind ORDER BY kind")?,
        "storedStatuses":db.optional_rows("statuses","SELECT status,count(*) AS count,count(DISTINCT problem) AS problems FROM statuses GROUP BY status ORDER BY status")?,
        "statusGroups":groups,
        "highlights":db.optional_rows("findings","SELECT problem,classification,substr(note,1,320) AS note FROM findings ORDER BY problem LIMIT 8")?
    }))
}

fn namespaces(db: &Db) -> Result<Dataset> {
    let mut counts = std::collections::BTreeMap::<String, u64>::new();
    for r in db.optional_rows("problems", "SELECT name FROM problems ORDER BY name")? {
        let name = r["name"].as_str().unwrap_or_default();
        let mut quoted = 0;
        let end = name
            .char_indices()
            .find_map(|(i, ch)| match ch {
                '«' => {
                    quoted += 1;
                    None
                }
                '»' => {
                    quoted = i32::max(0, quoted - 1);
                    None
                }
                '.' if quoted == 0 => Some(i),
                _ => None,
            })
            .unwrap_or(name.len());
        *counts.entry(name[..end].into()).or_default() += 1;
    }
    Ok(Dataset {
        total: counts.len() as u64,
        rows: counts
            .into_iter()
            .take(PAGE)
            .map(|(name, problems)| json!({ "name":name,"problems":problems }))
            .collect(),
        ..Default::default()
    })
}

pub(super) fn progress_sql(db: &Db) -> String {
    // UNION deduplicates a shared descendant within each family and terminates on cycles.
    // Use kind and record_kind as filters after the parent lookup. Without edge statistics,
    // either low-selectivity column can otherwise drive a scan at every recursive step.
    format!("WITH RECURSIVE reach(family,name) AS (
        SELECT p.name,p.name FROM projects r JOIN edges e ON e.parent=r.root AND +e.kind='sub' AND +e.record_kind='children'
        JOIN problems p ON p.name=e.child AND p.kind='group' WHERE r.origin='local'
        UNION SELECT reach.family,e.child FROM reach JOIN problems g ON g.name=reach.name AND g.kind='group'
        JOIN edges e ON e.parent=g.name AND +e.kind='sub' AND +e.record_kind='children')
        SELECT family,count(p.name) AS problems,count(*) FILTER (WHERE p.verdict='holds') AS holds,
        count(*) FILTER (WHERE p.verdict='fails') AS fails,count(*) FILTER (WHERE p.name IS NOT NULL AND coalesce(p.verdict,'unknown') NOT IN ('holds','fails')) AS open
        FROM reach LEFT JOIN ({}) p ON p.name=reach.name AND p.kind!='group' GROUP BY family ORDER BY family",problem_select(db))
}

fn progress(db: &Db) -> Result<Dataset> {
    let sql = progress_sql(db);
    let mut rows = db.optional_rows("projects edges problems", &sql)?;
    let total = rows.len() as u64;
    rows.truncate(PAGE);
    Ok(Dataset {
        total,
        series: Map::from_iter([("families".into(), json!(rows))]),
        rows,
        ..Default::default()
    })
}

pub(super) fn view(
    db: &Db,
    id: &str,
    out: &Path,
    project: &ProjectMeta,
    summary: &Value,
) -> Result<Dataset> {
    let ds = |required, select, order, facets: &[&str]| db.dataset(required, select, order, facets);
    match id {
        "summary" => {
            let rows = [
                "activeProblems",
                "holds",
                "fails",
                "open",
                "answers",
                "artifacts",
                "groups",
                "deprecated",
            ]
            .iter()
            .map(|&k| json!({"metric":k,"count":summary[k]}))
            .collect::<Rows>();
            Ok(Dataset {
                total: rows.len() as u64,
                rows,
                ..Default::default()
            })
        }
        "browse" => namespaces(db),
        "progress" => progress(db),
        "problems" => ds(
            "problems",
            &problem_select(db),
            "name",
            &["kind", "summary", "verdict"],
        ),
        "graph" => {
            let mut d = ds(
                "projects edges",
                "SELECT e.parent,e.child,e.kind FROM edges e JOIN projects p ON p.root=e.parent AND p.origin='local'",
                "child,kind",
                &["kind"],
            )?;
            // Include the focus and visible endpoints with their recorded verdicts.
            let nodes = format!("WITH root AS (SELECT root FROM projects WHERE origin='local' LIMIT 1),
                visible(name) AS (SELECT root FROM root UNION SELECT child FROM
                (SELECT child FROM edges JOIN root ON parent=root.root ORDER BY child,kind LIMIT {PAGE}))
                SELECT p.name,p.kind,p.title,p.summary,p.verdict FROM ({}) p JOIN visible ON visible.name=p.name ORDER BY p.name", problem_select(db));
            d.series.insert(
                "nodes".into(),
                json!(db.optional_rows("projects edges problems", &nodes)?),
            );
            Ok(d)
        }
        "formal" => ds(
            "logic_rows",
            "SELECT name,title,variant,institution,row_order FROM logic_rows",
            "coalesce(row_order,999),name",
            &["variant"],
        ),
        "logics" => {
            let mut parts = vec![];
            for (t, k) in [
                ("institutions", "institution"),
                ("rooms", "room"),
                ("comorphisms", "comorphism"),
                ("morphisms", "morphism"),
                ("corridors", "corridor"),
            ] {
                if db.has(t) {
                    parts.push(format!("SELECT name,title,decl,'{k}' AS kind FROM {t}"));
                }
            }
            if parts.is_empty() {
                Ok(Dataset::default())
            } else {
                ds("", &parts.join(" UNION ALL "), "kind,name", &["kind"])
            }
        }
        "systems" => {
            let mut d = ds(
                "consequence_systems",
                "SELECT name,title,op,reading,interpretation,room FROM consequence_systems",
                "name",
                &["op", "reading"],
            )?;
            d.series.insert(
                "byOperation".into(),
                d.facets.get("op").cloned().unwrap_or(json!([])),
            );
            Ok(d)
        }
        "interpretations" => {
            let mut parts = vec![];
            for (t, k) in [
                ("language_interpretations", "language"),
                ("consequence_interpretations", "system"),
            ] {
                if db.has(t) {
                    parts.push(format!(
                        "SELECT name,decl,input,abi,environment,'{k}' AS kind FROM {t}"
                    ));
                }
            }
            if parts.is_empty() {
                Ok(Dataset::default())
            } else {
                ds("", &parts.join(" UNION ALL "), "kind,name", &["kind"])
            }
        }
        "languages" => ds(
            "languages",
            "SELECT name,title,domain,op,decl,semantics FROM languages",
            "name",
            &["op", "domain"],
        ),
        "corpus" => {
            let mut d = ds(
                "corpus_artifacts",
                "SELECT id,project,version,target,optimization,stripping,name,sha256,json_extract(metadata,'$.build.configuration') AS configuration,json_extract(metadata,'$.lean_status') AS lean_status FROM corpus_artifacts",
                "project,version,target,optimization,stripping,name,id",
                &[
                    "project",
                    "version",
                    "target",
                    "optimization",
                    "stripping",
                    "configuration",
                ],
            )?;
            d.series.insert(
                "metadata".into(),
                json!(db.optional_rows(
                    "corpus_meta",
                    "SELECT key,value FROM corpus_meta ORDER BY key LIMIT 32"
                )?),
            );
            Ok(d)
        }
        "ir" => ds(
            "ir_families ir_subsets ir_models ir_syntax_kinds",
            "SELECT f.name AS family,s.name AS subset,k.title AS syntax,m.name AS model,m.semantics,m.institution FROM ir_families f LEFT JOIN ir_subsets s ON s.family=f.name LEFT JOIN ir_syntax_kinds k ON k.name=s.syntax_kind LEFT JOIN ir_models m ON m.subset=s.name",
            "family,subset,model",
            &["family"],
        ),
        "containers" => ds(
            "edges problems",
            &format!(
                "SELECT p.name,p.title,p.expect,p.summary,p.verdict,e.pos FROM edges e JOIN ({}) p ON p.name=e.child WHERE e.parent='containers.examples' AND e.record_kind='children'",
                problem_select(db)
            ),
            "pos,name",
            &["verdict"],
        ),
        "machines" => ds(
            "machines",
            "SELECT name,n_states,n_labels,n_edges,deterministic,module FROM machines",
            "name",
            &["deterministic"],
        ),
        "artifacts" => ds(
            "artifacts",
            "SELECT name,cid,type,size,registry FROM artifacts",
            "name,cid",
            &["type"],
        ),
        "values" => ds(
            "value_defs",
            "SELECT name,format,parses,module FROM value_defs",
            "name",
            &["format"],
        ),
        "formats" => ds(
            "formats",
            "SELECT name,input,value_type,base,printer,module FROM formats",
            "name",
            &["input"],
        ),
        "sql" => ds(
            "",
            "SELECT name,type FROM sqlite_schema WHERE type IN ('table','view')",
            "name",
            &["type"],
        ),
        "schema" => ds(
            "",
            "SELECT name,type FROM sqlite_schema WHERE type IN ('table','view') AND name NOT LIKE 'sqlite_%'",
            "type,name",
            &["type"],
        ),
        "docs" => sidecars::docs(out, project),
        _ => sidecars::view(out, id),
    }
}

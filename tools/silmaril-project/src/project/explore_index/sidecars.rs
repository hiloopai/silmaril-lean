//! Project only display fields from the *packaged* public inventories. Missing sidecars
//! are ordinary on standalone projects; malformed or unreadable published inputs are errors.
use super::*;
use std::collections::BTreeMap;

fn read(out: &Path, path: &str) -> Result<Option<Value>> {
    let file = out.join(path);
    super::super::explore::ensure_no_symlink_ancestors(file.parent().unwrap()).into_diagnostic()?;
    match fs::symlink_metadata(&file) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).into_diagnostic(),
        Ok(m) if !m.is_file() => bail!("expected a regular Explorer sidecar at {}", file.display()),
        Ok(_) => Ok(Some(
            serde_json::from_reader(fs::File::open(&file).into_diagnostic()?)
                .into_diagnostic()
                .wrap_err_with(|| file.display().to_string())?,
        )),
    }
}

fn project(row: &Value, fields: &[&str]) -> Value {
    Value::Object(
        fields
            .iter()
            .filter_map(|&k| {
                row.get(k)
                    .filter(|v| !v.is_array() && !v.is_object())
                    .map(|v| (k.to_owned(), v.clone()))
            })
            .collect(),
    )
}

pub(super) fn docs(out: &Path, meta: &ProjectMeta) -> Result<Dataset> {
    let Some(index) = &meta.docs_index else {
        return Ok(Dataset::default());
    };
    fn walk(path: &Path, root: &Path, rows: &mut Rows) -> Result<()> {
        for ent in fs::read_dir(path).into_diagnostic()? {
            let ent = ent.into_diagnostic()?;
            let kind = ent.file_type().into_diagnostic()?;
            let path = ent.path();
            if kind.is_dir() {
                walk(&path, root, rows)?
            } else if kind.is_file() && path.extension().is_some_and(|x| x == "md") {
                rows.push(json!({"path":path.strip_prefix(root).unwrap().to_string_lossy(),"bytes":ent.metadata().into_diagnostic()?.len()}));
            }
        }
        Ok(())
    }
    let root = out.join("_docs");
    let mut rows = vec![];
    walk(&root, &root, &mut rows)?;
    rows.sort_by(|a, b| {
        (a["path"] != *index, a["path"].as_str()).cmp(&(b["path"] != *index, b["path"].as_str()))
    });
    let total = rows.len() as u64;
    rows.truncate(PAGE);
    Ok(Dataset {
        total,
        rows,
        series: Map::from_iter([("index".into(), json!(index))]),
        ..Default::default()
    })
}

pub(super) fn view(out: &Path, id: &str) -> Result<Dataset> {
    let (path, collections, fields): (&str, &[&str], &[&str]) = match id {
        "wasm" => (
            "wasm/index.json",
            &["components", "modules"],
            &["kind", "slug", "title", "size", "imports", "exports"],
        ),
        "elf" => (
            "elf/index.json",
            &["files"],
            &[
                "slug",
                "title",
                "path",
                "size",
                "type",
                "machine",
                "sections",
                "functions",
                "theorems",
                "sha256",
            ],
        ),
        "wast" => (
            "wast/report.json",
            &["commands"],
            &["id", "file", "line", "type", "status", "invoke", "problem"],
        ),
        "component-tests" => (
            "component-tests/report.json",
            &["binaries"],
            &["name", "wasm", "size", "sha256", "lean", "strength"],
        ),
        "compiler" => (
            "compiler/api/corpus/index.json",
            &[""],
            &["declaration", "function_symbol", "status"],
        ),
        "c-artifacts" => ("compiler-artifacts/index.json", &[], &[]),
        _ => bail!("unknown Explorer collection {id}"),
    };
    let mut d = Dataset::default();
    if id == "compiler"
        && let Some(s) = read(out, "compiler/integration.json")?
    {
        d.series.insert("integration".into(), s);
    }
    let Some(source) = read(out, path)? else {
        return Ok(d);
    };
    if id == "c-artifacts" {
        let artifacts = source["artifacts"]
            .as_object()
            .ok_or_else(|| miette::miette!("missing artifacts in {path}"))?;
        for (sha, r) in artifacts.iter().filter(|(_, r)| r["tab"] == "c") {
            if d.rows.len() < PAGE {
                d.rows
                    .push(json!({"path":r["paths"][0],"sha256":sha,"size":r["size"]}));
            }
            d.total += 1;
        }
    }
    let mut counts = BTreeMap::<(&str, String), u64>::new();
    for &key in collections {
        let arr = if key.is_empty() {
            &source
        } else {
            &source[key]
        };
        let rows = arr
            .as_array()
            .ok_or_else(|| miette::miette!("expected an array at {path}#{key}"))?;
        d.total += rows.len() as u64;
        for r in rows {
            if d.rows.len() < PAGE {
                d.rows.push(project(r, fields));
            }
            for &field in match id {
                "wast" => &["file", "status"][..],
                "wasm" => &["kind"],
                "elf" => &["type"],
                _ => &[],
            } {
                if let Some(value) = r[field].as_str() {
                    *counts.entry((field, value.to_owned())).or_default() += 1
                }
            }
        }
    }
    for ((field, value), count) in counts {
        let facet = d
            .facets
            .entry(field)
            .or_insert_with(|| json!([]))
            .as_array_mut()
            .unwrap();
        facet.push(json!({"value":value,"count":count}));
    }
    for facet in d.facets.values_mut() {
        let values = facet.as_array_mut().unwrap();
        values.sort_by_key(|r| std::cmp::Reverse(r["count"].as_u64()));
        values.truncate(FACETS);
    }
    if id == "wast" {
        d.series.insert("counts".into(), source["counts"].clone());
    }
    Ok(d)
}

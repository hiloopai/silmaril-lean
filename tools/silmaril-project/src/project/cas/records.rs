use std::{collections::BTreeMap, sync::Arc};

use covalence_cas_object_index::{DomainId, ObjectId, ObjectIndex};
use covalence_cas_prolly::Map;
use covalence_cas_trait::Cas;
use covalence_lib_cid::O256;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, bail, miette};

use super::{
    schema::{self, Link, map, string},
    verify,
};
use crate::project::schema::{Database, Sql, column};

type Fields = BTreeMap<String, Value>;

fn rows(db: &Database, name: &str) -> Vec<Fields> {
    let Some((info, rows)) = db.tables.iter().find(|(info, _)| info.name == name) else {
        return Vec::new();
    };
    rows.iter()
        .map(|row| {
            info.columns
                .iter()
                .zip(row)
                .filter_map(|((name, _), value)| {
                    let value = match value {
                        Sql::Text(value) => string(value),
                        Sql::Int(value) => Value::Integer(*value),
                        Sql::Null => return None,
                    };
                    Some((column(name).to_owned(), value))
                })
                .collect()
        })
        .collect()
}

fn text<'a>(row: &'a Fields, key: &str) -> Result<&'a str> {
    match row.get(key) {
        Some(Value::String(value)) => Ok(value),
        _ => bail!("missing text field {key}"),
    }
}

fn select(row: &Fields, keys: &[&str]) -> Fields {
    keys.iter()
        .filter_map(|&key| row.get(key).map(|value| (key.to_owned(), value.clone())))
        .collect()
}

fn typed(kind: &str, mut fields: Fields) -> Value {
    fields.insert(
        "$type".into(),
        string(format!("vc.cov.silmaril.project.{kind}.v1")),
    );
    Value::Map(fields)
}

fn by(db: &Database, table: &str, key: &str) -> Result<BTreeMap<String, Vec<Fields>>> {
    let mut grouped = BTreeMap::<String, Vec<_>>::new();
    for row in rows(db, table) {
        grouped
            .entry(text(&row, key)?.to_owned())
            .or_default()
            .push(row);
    }
    Ok(grouped)
}

fn list(group: &BTreeMap<String, Vec<Fields>>, key: &str) -> Value {
    Value::List(
        group
            .get(key)
            .into_iter()
            .flatten()
            .cloned()
            .map(Value::Map)
            .collect(),
    )
}

fn identity(sid: &str) -> Result<O256> {
    let bytes = data_encoding::HEXLOWER
        .decode(sid.as_bytes())
        .into_diagnostic()?;
    Ok(O256::from_array(
        bytes
            .try_into()
            .map_err(|_| miette!("expected 32-byte SID"))?,
    ))
}

pub fn write(cas: Arc<dyn Cas>, snapshot: &mut Fields, db: &Database) -> Result<()> {
    let domain = DomainId(identity(text(snapshot, "project_sid")?)?);
    let parent = snapshot.get("parent").map(schema::link).transpose()?;
    let mut index = if let Some(parent) = parent {
        let parent = verify::snapshot(cas.as_ref(), parent)?;
        if let Some(cid) = verify::fields(&parent)?.get("object_index") {
            let previous = super::store::record(cas.as_ref(), schema::link(cid)?)?;
            let empty = Map::empty(cas.clone()).into_diagnostic()?.root();
            // Keep assigned numbers, including retired identities. Rebuild current bindings
            // and relations so objects removed from the snapshot are no longer resolvable.
            let base = map([
                ("$type", string("vc.cov.object-index.v1")),
                ("names", verify::field(&previous, "names")?.clone()),
                ("objects", Value::Link(empty)),
            ]);
            let cid = super::store::put_record(cas.as_ref(), &base)?;
            ObjectIndex::open(cas.clone(), cid).into_diagnostic()?
        } else {
            ObjectIndex::empty(cas.clone()).into_diagnostic()?
        }
    } else {
        ObjectIndex::empty(cas.clone()).into_diagnostic()?
    };

    let mut bindings = BTreeMap::<(String, String), (ObjectId, Value)>::new();
    let mut add_binding = |kind: &str, key: &str, record: &Value, sid_field: &str| -> Result<()> {
        let id = ObjectId(identity(text(verify::fields(record)?, sid_field)?)?);
        bindings.insert((kind.into(), key.into()), (id, record.clone()));
        Ok(())
    };
    let mut indexes = verify::fields(
        snapshot
            .get("indexes")
            .ok_or_else(|| miette!("missing indexes"))?,
    )?
    .clone();
    let artifact_index = Map::open_read_through(cas.clone(), schema::link(&indexes["artifacts"])?);
    for item in artifact_index.range(..).into_diagnostic()? {
        let (key, record) = item.into_diagnostic()?;
        add_binding(
            "artifacts",
            std::str::from_utf8(&key).into_diagnostic()?,
            &record,
            "artifact_sid",
        )?;
    }

    let mut semantic = BTreeMap::<String, Fields>::new();
    for (table, _) in &db.tables {
        if matches!(
            table.name,
            "objects" | "projects" | "problems" | "artifacts"
        ) {
            continue;
        }
        if !table.columns.iter().any(|(name, _)| *name == "sid") {
            continue;
        }
        for row in rows(db, table.name) {
            let sid = text(&row, "sid")?.to_owned();
            semantic
                .entry(sid)
                .or_default()
                .insert(table.name.into(), Value::Map(row));
        }
    }
    let locations = by(db, "decl_locations", "decl")?;
    let local_roots: Vec<_> = rows(db, "projects")
        .into_iter()
        .filter(|row| matches!(text(row, "origin"), Ok("local")))
        .filter_map(|mut row| row.remove("root"))
        .collect();
    let mut objects = BTreeMap::new();
    for row in rows(db, "objects") {
        let kind = text(&row, "kind")?;
        if kind == "problem" || kind == "artifact" {
            continue;
        }
        let key = format!("{kind}/{}", text(&row, "name")?);
        let mut record = select(&row, &["sid", "kind", "name", "module"]);
        record.insert("package".into(), string(text(&row, "project")?));
        let mut payload = semantic.remove(text(&row, "sid")?).unwrap_or_default();
        if let Some(decl) = payload
            .values()
            .find_map(|row| verify::field(row, "decl").ok())
            && let Value::String(decl) = decl
            && let Some(location) = locations.get(decl).and_then(|rows| rows.first())
        {
            record.insert("location".into(), Value::Map(location.clone()));
        }
        payload.insert("object".into(), Value::Map(row));
        record.insert("payload".into(), Value::Map(payload));
        let record = typed("object", record);
        add_binding("objects", &key, &record, "sid")?;
        objects.insert(key, record);
    }

    let args = by(db, "problem_args", "problem")?;
    let inputs = by(db, "problem_inputs", "problem")?;
    let instance_args = by(db, "instance_args", "problem")?;
    let statuses = by(db, "statuses", "problem")?;
    let summaries = by(db, "summary", "problem")?;
    let problem_rows = rows(db, "problems");
    let problem_sids = problem_rows
        .iter()
        .map(|row| Ok((text(row, "name")?.to_owned(), text(row, "sid")?.to_owned())))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let mut problems = BTreeMap::new();
    for row in problem_rows {
        let key = text(&row, "name")?.to_owned();
        let mut record = select(&row, &["sid", "name", "module", "decl"]);
        record.insert("node_kind".into(), row["kind"].clone());
        if let Some(expectation) = row.get("expect") {
            record.insert("expectation".into(), expectation.clone());
        }
        if let Ok(decl) = text(&row, "decl")
            && let Some(location) = locations.get(decl).and_then(|rows| rows.first())
        {
            record.insert("location".into(), Value::Map(location.clone()));
        }
        for (field, group) in [
            ("args", &args),
            ("inputs", &inputs),
            ("instance_args", &instance_args),
        ] {
            record.insert(field.into(), list(group, &key));
        }
        let (direct, derived): (Vec<_>, Vec<_>) =
            statuses.get(&key).into_iter().flatten().partition(|row| {
                matches!(text(row, "via_kind"), Ok("answers" | "solves" | "refutes"))
            });
        for (field, group) in [("direct_statuses", direct), ("derived_statuses", derived)] {
            record.insert(
                field.into(),
                Value::List(group.into_iter().cloned().map(Value::Map).collect()),
            );
        }
        if let Some(summary) = summaries.get(&key).and_then(|rows| rows.first()) {
            record.insert("verdict".into(), summary["verdict"].clone());
        }
        record.insert("payload".into(), Value::Map(row));
        let record = typed("problem", record);
        add_binding("problems", &key, &record, "sid")?;
        problems.insert(key, record);
    }

    let axioms = by(db, "answer_axioms", "decl")?;
    let mut answers = BTreeMap::new();
    for row in rows(db, "answers") {
        let key = text(&row, "decl")?.to_owned();
        let mut record = select(&row, &["decl", "problem", "module", "tier", "status"]);
        record.insert("source_kind".into(), row["source"].clone());
        if let Some(sid) = problem_sids.get(text(&row, "problem")?) {
            record.insert("problem_sid".into(), string(sid));
        }
        if let Some(location) = locations.get(&key).and_then(|rows| rows.first()) {
            record.insert("location".into(), Value::Map(location.clone()));
        }
        let axioms = axioms
            .get(&key)
            .into_iter()
            .flatten()
            .map(|row| row["axiom"].clone())
            .collect();
        record.insert("axioms".into(), Value::List(axioms));
        record.insert("payload".into(), Value::Map(row));
        answers.insert(key, typed("answer", record));
    }

    let mut edges = BTreeMap::new();
    let mut children = BTreeMap::<String, Vec<String>>::new();
    let mut relations = BTreeMap::<(ObjectId, ObjectId), Vec<Value>>::new();
    for row in rows(db, "edges") {
        let Value::Integer(pos) = row["pos"] else {
            bail!("invalid edge position")
        };
        let key = format!(
            "{}/{}/{pos:08}",
            text(&row, "record_kind")?,
            text(&row, "record_name")?
        );
        let mut record = select(
            &row,
            &[
                "record_kind",
                "record_name",
                "pos",
                "parent",
                "child",
                "via",
            ],
        );
        record.insert("edge_kind".into(), row["kind"].clone());
        let parent_name = text(&row, "parent")?;
        let child_name = text(&row, "child")?;
        children
            .entry(parent_name.to_owned())
            .or_default()
            .push(child_name.to_owned());
        let parent = problem_sids.get(parent_name);
        let child = problem_sids.get(child_name);
        for (field, sid) in [("parent_sid", parent), ("child_sid", child)] {
            if let Some(sid) = sid {
                record.insert(field.into(), string(sid));
            }
        }
        let record = typed("edge", record);
        if let (Some(parent), Some(child)) = (parent, child) {
            relations
                .entry((ObjectId(identity(parent)?), ObjectId(identity(child)?)))
                .or_default()
                .push(record.clone());
        }
        edges.insert(key, record);
    }

    let mut verdicts: BTreeMap<String, String> = summaries
        .iter()
        .filter_map(|(name, rows)| {
            Some((
                name.clone(),
                text(rows.first()?, "verdict").ok()?.to_owned(),
            ))
        })
        .collect();
    let groups: Vec<_> = problems
        .iter()
        .filter(|(_, value)| verify::field(value, "node_kind").ok() == Some(&string("group")))
        .map(|(name, _)| name.clone())
        .collect();
    let mut pending = groups.clone();
    while !pending.is_empty() {
        let before = pending.len();
        pending.retain(|name| {
            let kids = children.get(name).map(Vec::as_slice).unwrap_or_default();
            let Some(kids) = kids
                .iter()
                .map(|child| verdicts.get(child).map(String::as_str))
                .collect::<Option<Vec<_>>>()
            else {
                return true;
            };
            let verdict = if kids.contains(&"fails") {
                "fails"
            } else if kids.is_empty() || kids.contains(&"unknown") {
                "unknown"
            } else {
                "holds"
            };
            verdicts.insert(name.clone(), verdict.to_owned());
            false
        });
        if before == pending.len() {
            bail!("unresolved project group verdicts");
        }
    }
    for name in groups {
        let Some(Value::Map(problem)) = problems.get_mut(&name) else {
            unreachable!()
        };
        let kids = children
            .get(&name)
            .into_iter()
            .flatten()
            .map(|child| (child.clone(), string(&verdicts[child])))
            .collect();
        problem.insert("group_verdicts".into(), Value::Map(kids));
        problem.insert("verdict".into(), string(&verdicts[&name]));
        add_binding("problems", &name, &Value::Map(problem.clone()), "sid")?;
    }

    let mut markings = BTreeMap::new();
    for (table, kind, key_field) in [
        ("deprecations", "deprecation", "name"),
        ("findings", "finding", "problem"),
        ("expected_open", "expected_open", "problem"),
    ] {
        for row in rows(db, table) {
            let target = text(&row, key_field)?.to_owned();
            let key = format!("{kind}/{target}");
            let mut record = BTreeMap::from([
                ("kind".into(), string(kind)),
                ("key".into(), string(&target)),
                ("target".into(), string(target)),
            ]);
            if let Some(class) = row.get("classification").or_else(|| row.get("reason")) {
                record.insert("class".into(), class.clone());
            }
            if let Some(summary) = row.get("note") {
                record.insert("summary".into(), summary.clone());
            }
            record.insert("payload".into(), Value::Map(row));
            markings.insert(key, typed("marking", record));
        }
    }

    for (_, (id, record)) in bindings {
        index = index.put(id, &record).into_diagnostic()?;
        index = index.attach(domain, id).into_diagnostic()?.0;
    }
    for ((parent, child), records) in relations {
        index = index
            .put_relation(parent, child, &Value::List(records))
            .into_diagnostic()?;
    }
    let Value::Map(stats) = snapshot.get_mut("stats").expect("snapshot stats") else {
        unreachable!()
    };
    let root_verdicts = local_roots
        .into_iter()
        .filter_map(|root| {
            let Value::String(root) = root else {
                return None;
            };
            let verdict = verdicts.get(&root)?;
            Some((root, string(verdict)))
        })
        .collect();
    stats.insert("root_verdicts".into(), Value::Map(root_verdicts));
    for (name, entries) in [
        ("objects", objects),
        ("problems", problems),
        ("answers", answers),
        ("edges", edges),
        ("markings", markings),
    ] {
        let count = format!("{}_count", name.trim_end_matches('s'));
        stats.insert(
            count,
            Value::Integer(i64::try_from(entries.len()).into_diagnostic()?),
        );
        let entries = entries
            .into_iter()
            .map(|(key, value)| Ok((schema::key(&key)?, value)))
            .collect::<Result<Vec<_>>>()?;
        let map = Map::build(cas.clone(), entries).into_diagnostic()?;
        indexes.insert(name.into(), Value::Link(map.root()));
    }
    snapshot.insert("indexes".into(), Value::Map(indexes));
    let root: Link = index.root();
    if verify::field(&super::store::record(cas.as_ref(), root)?, "$type")?
        == &string("vc.cov.object-index.v2")
    {
        snapshot.insert("object_index".into(), Value::Link(root));
    }
    Ok(())
}

use std::{
    fs,
    path::{Component, Path},
    sync::Arc,
};

use covalence_cas_fs::{EntryKind, Trees};
use covalence_cas_trait::Cas;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, bail, miette};

use super::{
    schema::{self, Link},
    store,
    verify::{self, field},
};

fn relative(path: &str) -> Result<&Path> {
    let path = Path::new(path);
    if path.as_os_str().is_empty() || !path.components().all(|c| matches!(c, Component::Normal(_)))
    {
        bail!("unsafe materialization path {}", path.display());
    }
    Ok(path)
}

fn write(root: &Path, path: &Path, bytes: &[u8]) -> Result<()> {
    use std::io::Write;
    let path = root.join(path);
    fs::create_dir_all(path.parent().expect("path under root")).into_diagnostic()?;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .into_diagnostic()?;
    file.write_all(bytes).into_diagnostic()
}

fn tree(cas: &dyn Cas, trees: &Trees, cid: Link, root: &Path, depth: usize) -> Result<()> {
    if depth > 128 {
        bail!("source tree too deep");
    }
    let directory = trees
        .load(cid)
        .into_diagnostic()?
        .ok_or_else(|| miette!("missing source directory {cid}"))?;
    for entry in directory.children() {
        let name = relative(std::str::from_utf8(&entry.name).into_diagnostic()?)?;
        if name.components().count() != 1 {
            bail!("invalid directory entry");
        }
        match entry.kind {
            EntryKind::Directory => {
                let child = root.join(name);
                fs::create_dir(&child).into_diagnostic()?;
                tree(cas, trees, entry.cid, &child, depth + 1)?;
            }
            EntryKind::Leaf => write(root, name, &store::get(cas, entry.cid)?)?,
        }
    }
    Ok(())
}

pub fn run(cas: Arc<dyn Cas>, cid: Link, destination: &Path) -> Result<()> {
    if destination.exists() {
        bail!("materialization destination already exists");
    }
    verify::closure(cas.clone(), cid, None)?;
    let snapshot = verify::snapshot(cas.as_ref(), cid)?;
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let staging = tempfile::tempdir_in(parent).into_diagnostic()?;
    let root = staging.path().join("project");
    fs::create_dir(&root).into_diagnostic()?;
    let trees = Trees::new(cas.clone());
    tree(
        cas.as_ref(),
        &trees,
        schema::link(field(&snapshot, "source_tree")?)?,
        &root,
        0,
    )?;
    let artifacts = verify::index(&snapshot, "artifacts", cas.clone())?;
    for entry in artifacts.range(..).into_diagnostic()? {
        let (_, record) = entry.into_diagnostic()?;
        let Some(storage) = verify::fields(&record)?.get("storage") else {
            continue;
        };
        let bytes = verify::storage_bytes(cas.as_ref(), storage)?;
        let Value::List(paths) = field(&record, "paths")? else {
            bail!("invalid artifact paths");
        };
        for path in paths {
            let Value::String(path) = path else {
                bail!("invalid artifact path");
            };
            let path = relative(path)?;
            if root.join(path).is_file()
                && fs::read(root.join(path)).into_diagnostic()?.as_slice() == bytes.as_ref()
            {
                continue;
            }
            write(&root, path, &bytes)?;
        }
    }
    if let Some(dump) = verify::fields(&snapshot)?.get("dump") {
        let bytes = verify::storage_bytes(cas.as_ref(), field(dump, "storage")?)?;
        write(&root, Path::new(".lake/silmaril/dump.json"), &bytes)?;
    }
    if let Some(projection) = verify::fields(&snapshot)?.get("projection") {
        let projection = store::record(cas.as_ref(), schema::link(projection)?)?;
        for (field, path) in [
            ("canonical_sql", ".lake/silmaril/project.sql"),
            ("sqlite", ".lake/silmaril/project.sqlite"),
        ] {
            if let Some(storage) = verify::fields(&projection)?.get(field) {
                let bytes = verify::storage_bytes(cas.as_ref(), storage)?;
                write(&root, Path::new(path), &bytes)?;
            }
        }
    }
    fs::rename(root, destination).into_diagnostic()
}

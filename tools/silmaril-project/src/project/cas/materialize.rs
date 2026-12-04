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
        bail!("filesystem tree too deep");
    }
    let directory = trees
        .load(cid)
        .into_diagnostic()?
        .ok_or_else(|| miette!("missing filesystem directory {cid}"))?;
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
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let staging = tempfile::tempdir_in(parent).into_diagnostic()?;
    let root = staging.path().join("project");
    restore(cas, cid, &root, 0)?;
    fs::rename(root, destination).into_diagnostic()
}

fn restore(cas: Arc<dyn Cas>, cid: Link, root: &Path, depth: usize) -> Result<()> {
    if depth > 64 {
        bail!("project imports too deeply nested");
    }
    let snapshot = verify::snapshot(cas.as_ref(), cid)?;
    fs::create_dir(root).into_diagnostic()?;
    let trees = Trees::new(cas.clone());
    tree(
        cas.as_ref(),
        &trees,
        schema::link(field(&snapshot, "source_tree")?)?,
        root,
        0,
    )?;
    let manifest = crate::project::read_manifest(root).map_err(|e| miette!("{e}"))?;
    if let Some(registry) = manifest.and_then(|manifest| manifest.artifacts)
        && let Some(cid) = verify::fields(&snapshot)?.get("registry_blob")
    {
        let registry = relative(&registry)?;
        let bytes = store::get(cas.as_ref(), schema::link(cid)?)?;
        if !root.join(registry).exists() {
            write(root, registry, &bytes)?;
        }
    }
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
            write(root, path, &bytes)?;
        }
    }
    if let Some(dump) = verify::fields(&snapshot)?.get("dump") {
        let bytes = verify::storage_bytes(cas.as_ref(), field(dump, "storage")?)?;
        write(root, Path::new(".lake/silmaril/dump.json"), &bytes)?;
    }
    if let Some(projection) = verify::fields(&snapshot)?.get("projection") {
        let projection = store::record(cas.as_ref(), schema::link(projection)?)?;
        for (field, path) in [
            ("canonical_sql", ".lake/silmaril/project.sql"),
            ("sqlite", ".lake/silmaril/project.sqlite"),
        ] {
            if let Some(storage) = verify::fields(&projection)?.get(field) {
                let bytes = verify::storage_bytes(cas.as_ref(), storage)?;
                write(root, Path::new(path), &bytes)?;
            }
        }
        if let Some(site) = verify::fields(&projection)?.get("site") {
            // Restore what a gateway serves: the tree, then each mounted blob.
            let site = store::record(cas.as_ref(), schema::link(site)?)?;
            let out = root.join("_site");
            fs::create_dir(&out).into_diagnostic()?;
            tree(
                cas.as_ref(),
                &trees,
                schema::link(field(&site, "tree")?)?,
                &out,
                0,
            )?;
            if let Some(blobs) = verify::fields(&site)?.get("blobs") {
                for (path, storage) in verify::fields(blobs)? {
                    super::site::components(path)?;
                    let path = out.join(relative(&path[1..])?);
                    fs::create_dir_all(path.parent().expect("path under root"))
                        .into_diagnostic()?;
                    let mut file = fs::OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(path)
                        .into_diagnostic()?;
                    verify::storage_copy(cas.as_ref(), storage, &mut file)?;
                }
            }
        }
    }
    if let Value::List(imports) = field(&snapshot, "imports")? {
        let imports: Vec<_> = imports
            .iter()
            .filter_map(|entry| {
                let import = verify::fields(entry).ok()?;
                Some((import.get("package")?, import.get("snapshot")?))
            })
            .collect();
        if !imports.is_empty() {
            let bytes = fs::read(root.join("lake-manifest.json")).into_diagnostic()?;
            let lake: serde_json::Value = serde_json::from_slice(&bytes).into_diagnostic()?;
            for (package, cid) in imports {
                let Value::String(package) = package else {
                    bail!("invalid import package");
                };
                let entry = lake["packages"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .find(|entry| entry["type"] == "path" && entry["name"] == package.as_str())
                    .ok_or_else(|| miette!("no Lake path location for import {package}"))?;
                let path = relative(
                    entry["dir"]
                        .as_str()
                        .ok_or_else(|| miette!("invalid Lake import directory"))?,
                )?;
                let dir = root.join(path);
                fs::create_dir_all(dir.parent().expect("path under root")).into_diagnostic()?;
                restore(cas.clone(), schema::link(cid)?, &dir, depth + 1)?;
            }
        }
    }
    Ok(())
}

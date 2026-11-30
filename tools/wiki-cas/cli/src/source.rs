//! A pinned Git revision imported through the P08 importer (`covalence-git-import`), then
//! checked out again from the store rather than from the original repository.

use std::{
    collections::BTreeSet,
    fs,
    io::Write,
    path::{Component, Path},
    process::{Command, Stdio},
    sync::Arc,
};

use anyhow::{Context, Result, bail, ensure};
use covalence_cas_trait::Cas;
use covalence_git_import::{Importer, Index};
use covalence_git_object::{
    Kind, Lookup, Mode, Object, ObjectFormat, Objects, Oid, parse_commit, parse_tree, to_hex,
};
use covalence_lib_cid::{Bdasl, Cid};

/// What one import produced. Every object in the commit's closure was checked against its Git ID
/// before the importer stored it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceImport {
    /// The repository's object format.
    pub format: ObjectFormat,
    /// The pinned commit.
    pub commit: Oid,
    /// The commit's root tree.
    pub tree: Oid,
    /// The P08 index root: `(object format, Git ID) -> (kind, length, native CID)`.
    pub index_root: Cid<Bdasl>,
    /// Objects imported (commit closure only).
    pub objects: usize,
}

fn git(repo: &Path, args: &[&str], stdin: Option<&[u8]>) -> Result<Vec<u8>> {
    let mut child = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(args)
        .env("LC_ALL", "C")
        .stdin(if stdin.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("spawn git {args:?}"))?;
    if let Some(input) = stdin {
        let mut pipe = child.stdin.take().context("git stdin")?;
        // Write in a thread so a large output cannot deadlock against a full input pipe.
        let input = input.to_vec();
        let writer = std::thread::spawn(move || pipe.write_all(&input));
        let output = child.wait_with_output().context("wait for git")?;
        writer
            .join()
            .map_err(|_| anyhow::anyhow!("git stdin writer panicked"))??;
        ensure!(
            output.status.success(),
            "git {args:?} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        return Ok(output.stdout);
    }
    let output = child.wait_with_output().context("wait for git")?;
    ensure!(
        output.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(output.stdout)
}

/// Import exactly the objects reachable from `commit` (hex) in the stock-Git repository `repo`.
///
/// Stock Git only enumerates and reads bytes; each object is re-hashed under the repository's
/// object format and must equal the ID it was read under, so a lying `git` cannot substitute
/// content. The importer then indexes it under that exact ID.
pub fn import_commit(
    cas: Arc<dyn Cas>,
    repo: &Path,
    commit: &str,
) -> Result<(SourceImport, Index)> {
    let format_name = String::from_utf8(git(repo, &["rev-parse", "--show-object-format"], None)?)?;
    let format = ObjectFormat::from_name(format_name.trim())
        .with_context(|| format!("unsupported object format {format_name:?}"))?;
    let commit_id = format.from_hex(commit).context("commit ID")?;
    let listing = git(
        repo,
        &[
            "rev-list",
            "--objects",
            "--no-object-names",
            &to_hex(&commit_id),
        ],
        None,
    )?;
    let ids: BTreeSet<String> = String::from_utf8(listing)?
        .lines()
        .map(|line| line.trim().to_owned())
        .filter(|line| !line.is_empty())
        .collect();
    ensure!(!ids.is_empty(), "commit {commit} has no objects");
    let mut request = Vec::new();
    for id in &ids {
        request.extend_from_slice(id.as_bytes());
        request.push(b'\n');
    }
    let batch = git(repo, &["cat-file", "--batch"], Some(&request))?;

    let mut importer = Importer::new(cas.clone(), format);
    let mut rest = &batch[..];
    let mut seen = 0usize;
    while !rest.is_empty() {
        let end = rest
            .iter()
            .position(|&b| b == b'\n')
            .context("cat-file header")?;
        let header = std::str::from_utf8(&rest[..end]).context("cat-file header text")?;
        let mut fields = header.split(' ');
        let (Some(id), Some(kind), Some(len), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            bail!("unexpected cat-file header {header:?}");
        };
        let id = format.from_hex(id).context("object ID")?;
        let kind = Kind::from_name(kind.as_bytes())
            .map_err(|error| anyhow::anyhow!("object kind {kind:?}: {error}"))?;
        let len: usize = len.parse().context("object length")?;
        ensure!(
            rest.len() >= end + 2 + len && rest[end + 1 + len] == b'\n',
            "truncated cat-file output"
        );
        let object = Object::new(kind, rest[end + 1..end + 1 + len].to_vec());
        ensure!(
            object.id(format) == id,
            "object {} does not hash to its ID",
            to_hex(&id)
        );
        importer
            .insert(id, object)
            .with_context(|| format!("import {}", to_hex(&id)))?;
        seen += 1;
        rest = &rest[end + 2 + len..];
    }
    ensure!(
        seen == ids.len(),
        "git returned {seen} of {} objects",
        ids.len()
    );
    let index = importer.finish().context("finish P08 import")?;
    let Lookup::Found(object) = index
        .get(&commit_id)
        .context("read commit from the store")?
    else {
        bail!("commit {commit} missing after import");
    };
    ensure!(object.kind == Kind::Commit, "{commit} is not a commit");
    let tree = parse_commit(format, &object.content)
        .context("parse commit")?
        .tree;
    Ok((
        SourceImport {
            format,
            commit: commit_id,
            tree,
            index_root: index.root(),
            objects: seen,
        },
        index,
    ))
}

/// Write the tree `tree` from the store-backed `index` into the new directory `dest`.
///
/// Only regular and executable files and directories are representable in this fixture profile;
/// symlinks and gitlinks are refused explicitly. Returns the number of files written.
pub fn checkout(index: &dyn Objects, tree: Oid, dest: &Path) -> Result<usize> {
    ensure!(!dest.exists(), "{} already exists", dest.display());
    fs::create_dir_all(dest).with_context(|| format!("create {}", dest.display()))?;
    let mut files = 0;
    write_tree(index, tree, dest, &mut files)?;
    Ok(files)
}

fn write_tree(index: &dyn Objects, tree: Oid, dir: &Path, files: &mut usize) -> Result<()> {
    let Lookup::Found(object) = index.get(&tree).context("read tree")? else {
        bail!("tree {} is not in the store", to_hex(&tree));
    };
    ensure!(object.kind == Kind::Tree, "{} is not a tree", to_hex(&tree));
    for entry in parse_tree(index.format(), &object.content).context("parse tree")? {
        let name = std::str::from_utf8(entry.name).context("non-UTF-8 path in fixture profile")?;
        let mut components = Path::new(name).components();
        ensure!(
            matches!(
                (components.next(), components.next()),
                (Some(Component::Normal(_)), None)
            ),
            "unsafe tree entry name {name:?}"
        );
        let path = dir.join(name);
        match entry.mode {
            Mode::TREE => {
                fs::create_dir(&path).with_context(|| format!("create {}", path.display()))?;
                write_tree(index, entry.id, &path, files)?;
            }
            Mode::FILE | Mode::EXECUTABLE => {
                let Lookup::Found(blob) = index.get(&entry.id).context("read blob")? else {
                    bail!("blob {} is not in the store", to_hex(&entry.id));
                };
                ensure!(
                    blob.kind == Kind::Blob,
                    "{} is not a blob",
                    to_hex(&entry.id)
                );
                fs::write(&path, &blob.content)
                    .with_context(|| format!("write {}", path.display()))?;
                if entry.mode == Mode::EXECUTABLE {
                    use std::os::unix::fs::PermissionsExt;
                    fs::set_permissions(&path, fs::Permissions::from_mode(0o755))?;
                }
                *files += 1;
            }
            other => bail!("{name}: mode {:o} is outside the fixture profile", other.0),
        }
    }
    Ok(())
}

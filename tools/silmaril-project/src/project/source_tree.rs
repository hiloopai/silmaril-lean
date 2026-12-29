//! Hash a tracked subset of the live worktree without writing Git or CAS objects to disk.
use super::schema::{Database, source_tree as rows};
use covalence_cas_memory::MemoryCas;
use covalence_cas_vfs::{self as vfs, Entry, Profile};
use covalence_git_object::{self as git, Kind, Mode, ObjectFormat, Oid};
use covalence_lib_cid::{Bdasl, Blake3, Cid};
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};
use rustix::fs::{self, AtFlags, FileType, OFlags, Stat};
use std::{collections::BTreeMap, fs::File, io::Read, path::Path, process::Command, sync::Arc};

const PROFILE: Profile = Profile::CANDIDATE;

// The index supplies names only. Never run a clean filter, refresh the index or fetch objects.
fn git_output(dir: &Path, args: &[&str]) -> Result<String> {
    let mut cmd = Command::new("git");
    for (key, _) in std::env::vars_os() {
        if key.as_encoded_bytes().starts_with(b"GIT_") {
            cmd.env_remove(key);
        }
    }
    let output = cmd
        .current_dir(dir)
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_ALLOW_PROTOCOL", "")
        .args(["--no-optional-locks", "-c", "core.fsmonitor=false"])
        .args(args)
        .output()
        .into_diagnostic()
        .wrap_err("--source-tree requires git")?;
    if !output.status.success() {
        bail!(
            "--source-tree: git {} failed (requires a readable Git worktree)",
            args[0]
        );
    }
    String::from_utf8(output.stdout)
        .into_diagnostic()
        .wrap_err("--source-tree requires UTF-8 names")
}

fn excluded(path: &str) -> bool {
    path.split('/').any(|part| {
        matches!(
            part,
            ".git"
                | ".lake"
                | ".sil"
                | "_site"
                | "build"
                | "dist"
                | "target"
                | "node_modules"
                | "__pycache__"
        )
    }) || matches!(path.rsplit('/').next(), Some("project.sql" | "dump.json"))
        || [
            ".sqlite", ".sqlite3", ".db", "-wal", "-shm", "-journal", ".olean", ".ilean", ".o",
        ]
        .iter()
        .any(|suffix| path.ends_with(suffix))
}

// Compare existing command inputs/outputs by identity, including absolute paths and hard links.
fn generated(root: &File, paths: &[&Path]) -> Result<Vec<Stat>> {
    let mut files = Vec::new();
    for &path in paths {
        match fs::statat(root, path, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(stat) => {
                if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
                    bail!("--source-tree requires regular dump and output files");
                }
                files.push(stat);
            }
            Err(rustix::io::Errno::NOENT) => {}
            Err(e) => return Err(miette!("cannot identify dump or output: {e}")),
        }
    }
    Ok(files)
}

// Only the leaf itself may be a symlink. Open the parent beneath the project
// root, rejecting symlinks at every level, even when a directory is replaced.
fn open_parent(root: &File, parent: &str, _previous: &str) -> std::io::Result<File> {
    let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::DIRECTORY;
    // A single lookup checks search permission on ancestors, not read access.
    // Use it only for a prefix we already opened for reading on the last path.
    // Resolve from the root again, never from a cached directory descriptor.
    #[cfg(target_os = "linux")]
    if let Some((prefix, _)) = parent.rsplit_once('/')
        && Path::new(_previous).starts_with(prefix)
    {
        use fs::ResolveFlags;
        use rustix::io::Errno;
        match fs::openat2(
            root,
            parent,
            flags,
            fs::Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        ) {
            Ok(fd) => return Ok(fd.into()),
            // Older kernels, syscall filters, or a path too long for one syscall.
            Err(Errno::NOSYS | Errno::PERM | Errno::NAMETOOLONG) => {}
            Err(e) => return Err(e.into()),
        }
    }
    let mut dir = root.try_clone()?;
    for part in parent.split_terminator('/') {
        dir = fs::openat(&dir, part, flags, fs::Mode::empty())?.into();
    }
    Ok(dir)
}

fn read(dir: File, name: &str, generated: &[Stat]) -> std::io::Result<Option<(Mode, Vec<u8>)>> {
    let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let stat = fs::statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
    let same = |s: &Stat| s.st_dev == stat.st_dev && s.st_ino == stat.st_ino;
    if generated.iter().any(same) {
        return Ok(None);
    }
    match FileType::from_raw_mode(stat.st_mode) {
        FileType::Symlink => {
            let target = fs::readlinkat(&dir, name, Vec::new())?;
            Ok(Some((Mode::SYMLINK, target.into_bytes())))
        }
        FileType::RegularFile => {
            let mut file: File = fs::openat(
                &dir,
                name,
                flags | OFlags::NONBLOCK | OFlags::NOCTTY,
                fs::Mode::empty(),
            )?
            .into();
            if !same(&fs::fstat(&file)?) {
                return Err(std::io::Error::other("file replaced while opening"));
            }
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            let mode = if stat.st_mode & 0o100 != 0 {
                Mode::EXECUTABLE
            } else {
                Mode::FILE
            };
            Ok(Some((mode, bytes)))
        }
        _ => Err(std::io::Error::other("unsupported worktree file type")),
    }
}

struct Child {
    mode: Mode,
    oid: Oid,
    cid: String,
    entry: Entry,
}

fn leaf(format: ObjectFormat, mode: Mode, bytes: Vec<u8>) -> Result<Child> {
    let oid = format
        .hash_object_checked(Kind::Blob, &bytes)
        .into_diagnostic()?;
    let cid = Blake3::of(&bytes).to_string();
    // Compute the profile's chunked content link for large files. Only this
    // file's blocks are held in memory, and the SQL leaf CID is always flat.
    let entry = if mode == Mode::SYMLINK {
        Entry::symlink(bytes)
    } else {
        let content = vfs::file::store(&MemoryCas::default(), PROFILE, &bytes).into_diagnostic()?;
        Entry::File {
            content,
            executable: mode == Mode::EXECUTABLE,
        }
    };
    Ok(Child {
        mode,
        oid,
        cid,
        entry,
    })
}

fn directory(format: ObjectFormat, children: &[(&str, Child)]) -> Result<(Oid, Cid<Bdasl>)> {
    let git_entries: Vec<_> = children
        .iter()
        .map(|(name, child)| git::TreeEntry {
            mode: child.mode,
            name: name.as_bytes(),
            id: child.oid,
        })
        .collect();
    let body = git::encode_tree(format, &git_entries).into_diagnostic()?;
    let oid = format
        .hash_object_checked(Kind::Tree, &body)
        .into_diagnostic()?;
    let mut native = Vec::new();
    for (name, child) in children {
        native.push((
            vfs::Path::parse(name).into_diagnostic()?,
            child.entry.clone(),
        ));
    }
    let link = vfs::Tree::build(Arc::new(MemoryCas::default()), PROFILE, native)
        .into_diagnostic()?
        .root();
    Ok((oid, link))
}

fn split(path: &str) -> (&str, &str) {
    path.rsplit_once('/').unwrap_or(("", path))
}

/// Return false only for a directory without a worktree or indexed paths.
pub fn append(db: &mut Database, dir: &Path, outputs: &[&Path]) -> Result<bool> {
    let root = dir.canonicalize().into_diagnostic()?;
    let mut in_worktree = false;
    for ancestor in root.ancestors() {
        if ancestor.join(".git").try_exists().into_diagnostic()? {
            in_worktree = true;
            break;
        }
    }
    if !in_worktree {
        return Ok(false);
    }
    let repo = git_output(
        dir,
        &["rev-parse", "--is-inside-work-tree", "--show-object-format"],
    )?;
    let format = repo
        .trim_end()
        .strip_prefix("true\n")
        .and_then(ObjectFormat::from_name)
        .ok_or_else(|| miette!("--source-tree requires a SHA-1 or SHA-256 Git worktree"))?;
    let listing = git_output(dir, &["ls-files", "-t", "--stage", "-z", "--", "."])?;
    if listing.is_empty() {
        return Ok(false);
    }
    let root = File::open(dir).into_diagnostic()?;
    let generated = generated(&root, outputs)?;
    let mut blobs = BTreeMap::new();
    let mut pending = BTreeMap::from([("", Vec::new())]);

    let mut previous = "";
    for record in listing.split_terminator('\0') {
        let (header, path) = record
            .split_once('\t')
            .ok_or_else(|| miette!("invalid git ls-files record"))?;
        if path.split('/').any(|p| matches!(p, "" | "." | "..")) {
            bail!("invalid worktree path");
        }
        if excluded(path) {
            continue;
        }
        let fields: Vec<_> = header.split(' ').collect();
        match fields.as_slice() {
            [_, "160000", _, "0"] => continue, // gitlink, never a blob
            ["H", "100644" | "100755" | "120000", _, "0"] => {}
            _ => bail!("--source-tree: unmerged, sparse or unsupported index entry {path:?}"),
        }
        let (parent, name) = split(path);
        let file = open_parent(&root, parent, previous).and_then(|dir| read(dir, name, &generated));
        let (mode, bytes) = match file {
            Ok(Some(leaf)) => leaf,
            Ok(None) => continue,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue, // deleted
            Err(e) => bail!("--source-tree: cannot read {path:?}: {e}"),
        };
        let size = bytes.len() as u64;
        let child = leaf(format, mode, bytes)?;
        blobs
            .entry(child.cid.clone())
            .or_insert_with(|| rows::Blob {
                cid: child.cid.clone(),
                git_oid: git::to_hex(&child.oid),
                size,
            });
        previous = parent;
        pending.entry(parent).or_default().push((name, child));
    }

    let mut directories = BTreeMap::new();
    let mut entries = Vec::new();
    // A directory sorts after every strict prefix, so its children are complete.
    while let Some((path, children)) = pending.pop_last() {
        let (oid, link) = directory(format, &children)?;
        let cid = link.to_string();
        if !directories.contains_key(&cid) {
            directories.insert(
                cid.clone(),
                rows::Directory {
                    cid: cid.clone(),
                    git_oid: git::to_hex(&oid),
                },
            );
            for (name, child) in children {
                entries.push(rows::Entry {
                    parent_cid: cid.clone(),
                    name: name.into(),
                    mode: format!("{:06o}", child.mode.0),
                    child_cid: child.cid,
                });
            }
        }
        if path.is_empty() {
            db.push(&[rows::Root {
                selection_policy: "tracked-worktree-subset.v1".into(),
                encoding_profile: PROFILE.to_string(),
                git_format: format.name().into(),
                root_cid: cid,
            }]);
        } else {
            let (parent, name) = split(path);
            pending.entry(parent).or_default().push((
                name,
                Child {
                    mode: Mode::TREE,
                    oid,
                    cid,
                    entry: Entry::directory(link),
                },
            ));
        }
    }
    db.push(&directories.into_values().collect::<Vec<_>>());
    db.push(&blobs.into_values().collect::<Vec<_>>());
    db.push(&entries);
    Ok(true)
}

#[test]
fn repeated_prefix_never_follows_a_replaced_ancestor() {
    use std::{fs, os::unix::fs::symlink};

    let dir = tempfile::tempdir().unwrap();
    let root = File::open(dir.path()).unwrap();
    let parent = "src/lib/nested";
    fs::create_dir_all(dir.path().join(parent)).unwrap();
    let original = open_parent(&root, parent, "").unwrap();
    let again = open_parent(&root, parent, parent).unwrap();
    assert_eq!(
        rustix::fs::fstat(&original).unwrap().st_ino,
        rustix::fs::fstat(&again).unwrap().st_ino
    );

    // Even a link to the same directory inside the checkout must be rejected.
    fs::rename(dir.path().join("src"), dir.path().join("moved")).unwrap();
    symlink("moved", dir.path().join("src")).unwrap();
    assert!(open_parent(&root, parent, parent).is_err());
}

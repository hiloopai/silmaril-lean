use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read},
    path::Path,
    sync::Arc,
};

use covalence_cas_fs::{Entry, EntryKind, LeafMode, Trees};
use covalence_cas_trait::Cas;
use covalence_lib_cid::Format;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};

use super::{pack, schema::Link, store, xorb};

pub const SQLITE_NAME: &str = "project.sqlite";
pub const MAX_DEPTH: usize = 128;

pub(super) fn raw_limit(projection: bool) -> u64 {
    if projection {
        xorb::MAX_BLOCK_BYTES as u64
    } else {
        64 * 1024 * 1024
    }
}

pub fn name(bytes: &[u8]) -> Result<&str> {
    let name = std::str::from_utf8(bytes)
        .into_diagnostic()
        .wrap_err("non-UTF-8 Explorer filename")?;
    if matches!(name, "" | "." | "..")
        || name.contains(['/', '\\', ':'])
        || name.chars().any(char::is_control)
    {
        bail!("unsafe Explorer filename {name:?}");
    }
    Ok(name)
}

/// Large files of the bundle, keyed by absolute site path.
pub type Blobs = BTreeMap<String, Value>;

struct Packer<'a> {
    cas: Arc<dyn Cas>,
    sqlite: Option<&'a Path>,
    threshold: u64,
    blobs: Blobs,
}

/// Pack a static bundle. Files up to the threshold become raw leaves of the
/// returned tree. Larger files become Xorb `StorageRef` values in the returned
/// map and are omitted from the tree. A project projection supplies its own
/// database and reserves that root path.
pub fn pack(
    cas: Arc<dyn Cas>,
    root: &Path,
    sqlite: Option<&Path>,
    threshold: usize,
) -> Result<(Link, Blobs)> {
    let root: std::path::PathBuf = root.components().collect();
    for path in root.ancestors().filter(|p| !p.as_os_str().is_empty()) {
        if fs::symlink_metadata(path)
            .into_diagnostic()
            .wrap_err_with(|| format!("resolve Explorer directory {}", path.display()))?
            .is_symlink()
        {
            bail!(
                "Explorer directory path crosses a symlink: {}",
                path.display()
            );
        }
    }
    let mut packer = Packer {
        cas,
        sqlite,
        threshold: (threshold as u64).min(raw_limit(sqlite.is_some())),
        blobs: Blobs::new(),
    };
    let tree = packer.directory(&root, "", 0)?;
    Ok((tree, packer.blobs))
}

impl Packer<'_> {
    fn directory(&mut self, path: &Path, site_path: &str, depth: usize) -> Result<Link> {
        if depth > MAX_DEPTH {
            bail!("Explorer tree too deep");
        }
        let mut children = Vec::new();
        for entry in fs::read_dir(path)
            .into_diagnostic()
            .wrap_err_with(|| format!("read Explorer directory {}", path.display()))?
        {
            let entry = entry.into_diagnostic()?;
            let path = entry.path();
            let filename = entry.file_name();
            let filename = name(filename.as_encoded_bytes())?;
            let site_path = format!("{site_path}/{filename}");
            let kind = entry.file_type().into_diagnostic()?;
            if kind.is_symlink() {
                bail!("Explorer symlink: {}", path.display());
            }
            if let Some(sqlite) = self.sqlite
                && depth == 0
                && filename.eq_ignore_ascii_case(SQLITE_NAME)
            {
                if filename != SQLITE_NAME || !kind.is_file() {
                    bail!("reserved Explorer path must be a regular file named {SQLITE_NAME}");
                }
                check_sqlite(&path, sqlite)?;
            } else if kind.is_dir() {
                children.push(Entry {
                    name: filename.as_bytes().to_vec().into(),
                    kind: EntryKind::Directory,
                    cid: self.directory(&path, &site_path, depth + 1)?,
                });
            } else if kind.is_file() {
                let file = fs::File::open(&path).into_diagnostic()?;
                if file.metadata().into_diagnostic()?.len() > self.threshold {
                    let storage = xorb::storage(self.cas.as_ref(), file, true)
                        .wrap_err_with(|| format!("pack {}", path.display()))?;
                    self.blobs.insert(site_path, storage);
                    continue;
                }
                let mut bytes = Vec::new();
                file.take(self.threshold + 1)
                    .read_to_end(&mut bytes)
                    .into_diagnostic()?;
                if bytes.len() as u64 > self.threshold {
                    bail!(
                        "Explorer static asset {} grew while packing",
                        path.display()
                    );
                }
                children.push(pack::leaf(
                    filename,
                    store::put_raw(self.cas.as_ref(), bytes)?,
                ));
            } else {
                bail!(
                    "Explorer entry must be a regular file or directory: {}",
                    path.display()
                );
            }
        }
        pack::directory(self.cas.clone(), children)
    }
}

fn check_sqlite(path: &Path, sqlite: &Path) -> Result<()> {
    let mut actual = fs::File::open(path).into_diagnostic()?;
    let mut expected = fs::File::open(sqlite).into_diagnostic()?;
    let mut remaining = expected.metadata().into_diagnostic()?.len();
    if actual.metadata().into_diagnostic()?.len() != remaining {
        bail!("{} differs from projection.sqlite", path.display());
    }
    let mut left = [0; 64 * 1024];
    let mut right = [0; 64 * 1024];
    while remaining != 0 {
        let len = remaining.min(left.len() as u64) as usize;
        expected.read_exact(&mut left[..len]).into_diagnostic()?;
        match actual.read_exact(&mut right[..len]) {
            Ok(()) if left[..len] == right[..len] => {}
            Ok(()) => bail!("{} differs from projection.sqlite", path.display()),
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
                bail!("{} differs from projection.sqlite", path.display());
            }
            Err(e) => return Err(e).into_diagnostic(),
        }
        remaining -= len as u64;
    }
    if actual.read(&mut [0]).into_diagnostic()? != 0 {
        bail!("{} differs from projection.sqlite", path.display());
    }
    Ok(())
}

pub fn verify(cas: Arc<dyn Cas>, root: Link, projection: bool) -> Result<()> {
    let trees = Trees::new(cas.clone());
    let limit = raw_limit(projection);
    let mut pending = vec![(root, 0)];
    let mut depths = BTreeMap::new();
    let mut leaves = BTreeSet::new();
    while let Some((cid, depth)) = pending.pop() {
        if depth > MAX_DEPTH {
            bail!("Explorer tree too deep");
        }
        if depths.get(&cid).is_some_and(|previous| *previous >= depth) {
            continue;
        }
        depths.insert(cid, depth);
        let dir = trees
            .load(cid)
            .into_diagnostic()?
            .ok_or_else(|| miette!("missing Explorer directory {cid}"))?;
        if dir.mode() != LeafMode::Bytes {
            bail!("Explorer directory {cid} requires byte leaves");
        }
        for entry in dir.children() {
            let filename = name(&entry.name)?;
            if projection && depth == 0 && filename.eq_ignore_ascii_case(SQLITE_NAME) {
                bail!("Explorer tree contains reserved root path {filename}");
            }
            match entry.kind {
                EntryKind::Directory => pending.push((entry.cid, depth + 1)),
                EntryKind::Leaf => {
                    if entry.cid.format() != Format::BLAKE3 {
                        bail!("Explorer leaf {filename} requires a raw BLAKE3 CID");
                    }
                    if leaves.insert(entry.cid)
                        && store::get(cas.as_ref(), entry.cid)?.len() as u64 > limit
                    {
                        bail!(
                            "Explorer static asset {filename} exceeds the {limit}-byte raw block limit"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_invalid_nested_directory_mode_and_reserved_root() {
        let cas = Arc::new(covalence_cas_memory::MemoryCas::default());
        let trees = Trees::new(cas.clone());
        let child = trees
            .store(&covalence_cas_fs::Directory::new(LeafMode::Dasl, vec![]).unwrap())
            .unwrap();
        let root = pack::directory(
            cas.clone(),
            vec![Entry {
                name: b"nested".to_vec().into(),
                kind: EntryKind::Directory,
                cid: child,
            }],
        )
        .unwrap();
        assert!(
            verify(cas.clone(), root, false)
                .unwrap_err()
                .to_string()
                .contains("requires byte leaves")
        );

        let blob = store::put_raw(cas.as_ref(), vec![]).unwrap();
        let root = pack::directory(cas.clone(), vec![pack::leaf(SQLITE_NAME, blob)]).unwrap();
        assert!(
            verify(cas, root, true)
                .unwrap_err()
                .to_string()
                .contains("reserved root path")
        );
    }
}

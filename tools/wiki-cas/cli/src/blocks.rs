//! A directory of content-addressed blocks, `DIR/blocks/<CID>`, as handed to the hosted P06
//! publisher and the browser verifier. Every read re-checks the bytes against the file's CID.

use std::{fs, path::Path};

use anyhow::{Context, Result, ensure};
use covalence_lib_cid::{Bdasl, Cid, Fact};

/// Write `bytes` under `cid` after checking that they hash to it. An existing file must already
/// hold identical bytes; a differing file is reported, never overwritten.
pub fn write(dir: &Path, cid: &Cid<Bdasl>, bytes: &[u8]) -> Result<()> {
    Fact::new(*cid, bytes.to_vec().into())
        .with_context(|| format!("{cid} does not name these bytes"))?;
    let blocks = dir.join("blocks");
    fs::create_dir_all(&blocks)?;
    let path = blocks.join(cid.to_string());
    if let Ok(existing) = fs::read(&path) {
        ensure!(
            existing == bytes,
            "{} already holds different bytes",
            path.display()
        );
        return Ok(());
    }
    let tmp = blocks.join(format!(".{cid}.tmp"));
    fs::write(&tmp, bytes)?;
    fs::rename(&tmp, &path)?;
    Ok(())
}

/// Read and check the block `cid`.
pub fn read(dir: &Path, cid: &Cid<Bdasl>) -> Result<Vec<u8>> {
    let path = dir.join("blocks").join(cid.to_string());
    let bytes = fs::read(&path).with_context(|| format!("read {}", path.display()))?;
    Fact::new(*cid, bytes.clone().into())
        .with_context(|| format!("{} is corrupt", path.display()))?;
    Ok(bytes)
}

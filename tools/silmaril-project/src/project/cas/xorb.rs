//! Portable Xorb packing of large files within the site block size budget.

use std::io::{self, Read};

use covalence_cas_trait::{Cas, PutDrisl};
use covalence_cas_xorb::{
    BlobManifest, XorbBuilder, XorbPackOptions, XorbSlice, chunk_reader, put_large_blob,
};
use covalence_lib_cid::{Blake3, Cid, Format};
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result, bail, miette};
use sha2::{Digest, Sha256};

use super::schema::{map, string};
use crate::project::hash::hex;

pub const MAX_BLOCK_BYTES: usize = 32 * 1024 * 1024;
// Reserve room for Xorb's per-chunk headers, footer, and CAR section CID.
const PACK_PAYLOAD_BYTES: usize = 31 * 1024 * 1024;

/// Stream a file into Xorb packs and describe it as a `xorb` `StorageRef`.
/// Bounded packing keeps every block within [`MAX_BLOCK_BYTES`].
pub fn storage(cas: &dyn Cas, reader: impl Read, bounded: bool) -> Result<Value> {
    let mut reader = ShaReader {
        reader,
        sha: Sha256::new(),
    };
    let (blob, manifest) = if bounded {
        pack(cas, &mut reader)?
    } else {
        // Preserve the existing pack layout for legacy dump-only snapshots.
        put_large_blob(cas, &mut reader, &Default::default()).into_diagnostic()?
    };
    Ok(map([
        ("kind", string("xorb")),
        ("manifest", Value::Link(manifest.cast().into_diagnostic()?)),
        ("raw_cid", string(blob.blob_cid().to_string())),
        (
            "size",
            Value::Integer(i64::try_from(blob.total_bytes()).into_diagnostic()?),
        ),
        ("sha256", string(hex(&reader.sha.finalize()))),
    ]))
}

struct ShaReader<R> {
    reader: R,
    sha: Sha256,
}

impl<R: Read> Read for ShaReader<R> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        let n = self.reader.read(bytes)?;
        self.sha.update(&bytes[..n]);
        Ok(n)
    }
}

pub fn pack(cas: &dyn Cas, reader: impl Read) -> Result<(BlobManifest, Cid)> {
    let options = XorbPackOptions::default();
    let mut builder = XorbBuilder::new(options.compression);
    let mut slices = Vec::new();
    let mut pending = Vec::<(u32, u32, u64)>::new();
    let mut pack_len = 0;
    let mut total = 0u64;
    let mut hash = blake3::Hasher::new();
    for chunk in chunk_reader(reader, options.chunker) {
        let chunk = chunk.into_diagnostic()?;
        hash.update(&chunk);
        total += chunk.len() as u64;
        let index = if pack_len + chunk.len() <= PACK_PAYLOAD_BYTES {
            builder.push_chunk(&chunk).into_diagnostic()?
        } else {
            None
        };
        let index = match index {
            Some(index) => index,
            None => {
                let next = XorbBuilder::new(options.compression);
                flush(
                    cas,
                    std::mem::replace(&mut builder, next),
                    &mut pending,
                    &mut slices,
                )?;
                pack_len = 0;
                builder
                    .push_chunk(&chunk)
                    .into_diagnostic()?
                    .ok_or_else(|| miette!("chunk does not fit an empty Xorb pack"))?
            }
        };
        pack_len += chunk.len();
        if let Some((_, end, len)) = pending.last_mut()
            && *end == index
        {
            *end += 1;
            *len += chunk.len() as u64;
        } else {
            pending.push((index, index + 1, chunk.len() as u64));
        }
    }
    if !pending.is_empty() {
        flush(cas, builder, &mut pending, &mut slices)?;
    }
    let raw = Blake3::new(Format::BLAKE3, hash.finalize().as_bytes()).into_diagnostic()?;
    let manifest = BlobManifest::new(raw, total, slices).into_diagnostic()?;
    let cid = cas
        .put_bdasl(manifest.encode().into_diagnostic()?)
        .into_diagnostic()?;
    Ok((manifest, cid.into()))
}

fn flush(
    cas: &dyn Cas,
    builder: XorbBuilder,
    pending: &mut Vec<(u32, u32, u64)>,
    slices: &mut Vec<XorbSlice>,
) -> Result<()> {
    let bytes = builder.finish().to_bytes();
    if bytes.len() > MAX_BLOCK_BYTES {
        bail!("Xorb pack exceeds the 32 MiB block limit");
    }
    let expected = Cid::from(Blake3::of(&bytes));
    let cid = cas.put(bytes).into_diagnostic()?;
    if !cid.same_multihash(&expected) {
        bail!("CAS returned a different CID for a Xorb pack");
    }
    slices.extend(
        pending
            .drain(..)
            .map(|(chunk_start, chunk_end, uncompressed_len)| XorbSlice {
                xorb_cid: expected,
                chunk_start,
                chunk_end,
                uncompressed_len,
            }),
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use covalence_cas_trait::Get;

    #[test]
    fn incompressible_sqlite_payload_fits_portable_blocks() {
        let mut bytes = vec![0; MAX_BLOCK_BYTES + 4096];
        blake3::Hasher::new().finalize_xof().fill(&mut bytes);
        let cas = covalence_cas_memory::MemoryCas::default();
        let (manifest, cid) = pack(&cas, bytes.as_slice()).unwrap();
        assert_eq!(manifest.blob_cid(), Blake3::of(&bytes));
        assert!(manifest.slices().len() > 1);
        for slice in manifest.slices() {
            assert!(cas.size_unchecked(&slice.xorb_cid).unwrap().unwrap() < MAX_BLOCK_BYTES as u64);
        }
        assert!(cas.size_unchecked(&manifest.blob_cid()).unwrap().is_none());
        assert_eq!(
            covalence_cas_xorb::get_large_blob_bytes(&cas, &cid)
                .unwrap()
                .as_ref(),
            bytes,
        );
    }
}

use std::{
    fs,
    io::{self, Write},
    path::PathBuf,
    sync::Arc,
};

use covalence_cas_memory::MemoryCas;
use covalence_cas_redb::RedbCas;
use covalence_cas_trait::{AsyncGet, AsyncPut, Cas, CasFuture, Error, Get, GetExt, Put, ready};
use covalence_lib_cid::{Blake3, Cid};
use covalence_lib_data::Bytes;
use miette::{IntoDiagnostic, Result, bail};

use super::schema::{self, Link};
use covalence_lib_dasl::Value;

struct DirectoryCas(PathBuf);

pub fn digest_path(key: &Blake3) -> String {
    let digest = data_encoding::BASE32_NOPAD
        .encode(key.digest())
        .to_ascii_lowercase();
    format!("blake3/{digest}/bytes")
}

impl DirectoryCas {
    fn path(&self, key: &Blake3) -> PathBuf {
        self.0.join(digest_path(key))
    }
}

fn io_error(source: io::Error) -> Error {
    Error::Io { source }
}

impl Get for DirectoryCas {
    fn get_unchecked(&self, key: &Cid) -> std::result::Result<Option<Bytes>, Error> {
        let key = key.raw_blake3().ok_or(Error::Mismatch)?;
        match fs::read(self.path(&key)) {
            Ok(bytes) => Ok(Some(bytes.into())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(io_error(e)),
        }
    }
}

impl Put for DirectoryCas {
    fn put(&self, bytes: Bytes) -> std::result::Result<Cid, Error> {
        let key = Blake3::of(&bytes);
        let path = self.path(&key);
        let parent = path.parent().expect("block path has a parent");
        fs::create_dir_all(parent).map_err(io_error)?;
        let mut temp = tempfile::NamedTempFile::new_in(parent).map_err(io_error)?;
        temp.write_all(&bytes).map_err(io_error)?;
        temp.persist(path).map_err(|e| io_error(e.error))?;
        Ok(key.into())
    }
}

impl AsyncGet for DirectoryCas {
    fn aget_unchecked<'a>(&'a self, key: &'a Cid) -> CasFuture<'a, Option<Bytes>> {
        ready(self.get_unchecked(key))
    }
}

impl AsyncPut for DirectoryCas {
    fn aput(&self, bytes: Bytes) -> CasFuture<'_, Cid> {
        ready(self.put(bytes))
    }
}

impl Cas for DirectoryCas {}

pub fn open(spec: &str, read_car: bool) -> Result<Arc<dyn Cas>> {
    let (kind, path) = spec
        .split_once(':')
        .ok_or_else(|| miette::miette!("expected dir:, redb:, or car: store"))?;
    if path.is_empty() {
        bail!("store path is empty");
    }
    match kind {
        "public" if read_car => super::http::open(path, false),
        "hosted" => super::http::open(path, true),
        "dir" => Ok(Arc::new(DirectoryCas(path.into()))),
        "redb" => {
            let db = if read_car || std::path::Path::new(path).exists() {
                RedbCas::open(path)
            } else {
                RedbCas::create(path)
            };
            Ok(Arc::new(db.into_diagnostic()?))
        }
        "car" => {
            let cas = Arc::new(MemoryCas::default());
            if read_car {
                covalence_cas_car::import_car(
                    cas.as_ref(),
                    fs::File::open(path).into_diagnostic()?,
                    &covalence_cas_car::CarLimits::default(),
                )
                .into_diagnostic()?;
            }
            Ok(cas)
        }
        _ => bail!("unknown store kind {kind:?}"),
    }
}

pub fn finish(spec: &str, cas: &dyn Cas, root: Link) -> Result<()> {
    if let Some(path) = spec.strip_prefix("car:") {
        let path = std::path::Path::new(path);
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(std::path::Path::new("."));
        let mut temp = tempfile::NamedTempFile::new_in(parent).into_diagnostic()?;
        covalence_cas_car::export_closure_to(
            cas,
            &[root.into()],
            &Default::default(),
            temp.as_file_mut(),
        )
        .into_diagnostic()?;
        temp.persist(path).into_diagnostic()?;
    }
    Ok(())
}

pub fn get(cas: &dyn Cas, cid: Link) -> Result<Bytes> {
    cas.get_fact(&cid.into())
        .into_diagnostic()?
        .map(|f| f.bytes().clone())
        .ok_or_else(|| miette::miette!("missing block {cid}"))
}

pub fn record(cas: &dyn Cas, cid: Link) -> Result<Value> {
    schema::decode(cid, &get(cas, cid)?)
}

pub fn put_record(cas: &dyn Cas, value: &Value) -> Result<Link> {
    let (cid, bytes) = schema::encode(value)?;
    cas.put(bytes.into()).into_diagnostic()?;
    Ok(cid)
}

pub fn put_raw(cas: &dyn Cas, bytes: Vec<u8>) -> Result<Link> {
    cas.put(bytes.into())
        .into_diagnostic()?
        .cast()
        .into_diagnostic()
}

/// A logical Xorb blob exposed as a raw CID for the SQLite CAS range reader.
pub struct XorbBlob {
    inner: Arc<dyn Cas>,
    manifest: Cid,
    pub cid: Blake3,
    size: u64,
}

impl XorbBlob {
    pub fn open(inner: Arc<dyn Cas>, manifest: Cid) -> Result<Self> {
        let xorb =
            covalence_cas_xorb::XorbStore::open(inner.as_ref(), &manifest).into_diagnostic()?;
        let cid = xorb.manifest().blob_cid();
        let size = xorb.manifest().total_bytes();
        Ok(Self {
            inner,
            manifest,
            cid,
            size,
        })
    }
}

impl Get for XorbBlob {
    fn get_unchecked(&self, key: &Cid) -> std::result::Result<Option<Bytes>, Error> {
        if key.raw_blake3() != Some(self.cid) {
            return Ok(None);
        }
        covalence_cas_xorb::get_large_blob_bytes(self.inner.as_ref(), &self.manifest)
            .map(Some)
            .map_err(|e| Error::Backend {
                source: Box::new(e),
            })
    }

    fn size_unchecked(&self, key: &Cid) -> std::result::Result<Option<u64>, Error> {
        Ok((key.raw_blake3() == Some(self.cid)).then_some(self.size))
    }

    fn get_range_unchecked(
        &self,
        key: &Cid,
        start: u64,
        len: u64,
    ) -> std::result::Result<Option<Bytes>, Error> {
        if key.raw_blake3() != Some(self.cid) {
            return Ok(None);
        }
        let len = len.min(self.size.saturating_sub(start));
        if len == 0 {
            return Ok(Some(Bytes::default()));
        }
        covalence_cas_xorb::read_large_blob_range(self.inner.as_ref(), &self.manifest, start, len)
            .map(Some)
            .map_err(|e| Error::Backend {
                source: Box::new(e),
            })
    }
}

impl Put for XorbBlob {
    fn put(&self, _bytes: Bytes) -> std::result::Result<Cid, Error> {
        Err(io_error(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "read-only Xorb blob",
        )))
    }
}

impl AsyncGet for XorbBlob {
    fn aget_unchecked<'a>(&'a self, key: &'a Cid) -> CasFuture<'a, Option<Bytes>> {
        ready(self.get_unchecked(key))
    }
}

impl AsyncPut for XorbBlob {
    fn aput(&self, bytes: Bytes) -> CasFuture<'_, Cid> {
        ready(self.put(bytes))
    }
}

impl Cas for XorbBlob {}

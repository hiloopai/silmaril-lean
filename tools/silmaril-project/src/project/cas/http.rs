use std::{
    io,
    num::NonZeroUsize,
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

use covalence_cas_trait::{AsyncGet, AsyncPut, Cas, CasFuture, Error, Get, GetExt, Put, ready};
use covalence_lib_cid::{Blake3, Cid, Format};
use covalence_lib_data::Bytes;
use miette::{IntoDiagnostic, Result, WrapErr, bail, miette};

use super::{schema::Link, store::digest_path, verify};

struct HttpCas {
    base: String,
    agent: ureq::Agent,
    hosted: bool,
    token: Option<String>,
    xorb: Option<(Blake3, super::schema::Link)>,
}

pub fn open(base: &str, hosted: bool) -> Result<Arc<dyn Cas>> {
    Ok(Arc::new(HttpCas::open(base, hosted)?))
}

impl HttpCas {
    fn open(base: &str, hosted: bool) -> Result<Self> {
        Self::open_with_pool(base, hosted, None)
    }

    fn open_with_pool(base: &str, hosted: bool, workers: Option<NonZeroUsize>) -> Result<Self> {
        if !base.starts_with("https://") && !base.starts_with("http://") {
            bail!("HTTP store requires an HTTP(S) URL");
        }
        let token = if hosted {
            std::env::var("SIL_CAS_TOKEN").ok()
        } else {
            None
        };
        if token.is_some() && !base.starts_with("https://") {
            bail!("bearer authentication requires HTTPS");
        }
        let mut config = ureq::Agent::config_builder()
            .max_redirects(0)
            .timeout_global(Some(Duration::from_secs(60)));
        // Keep room for each site worker's connection between blocks. The
        // default per-host idle limit is only three, even with 16 workers.
        if let Some(workers) = workers {
            config = config
                .max_idle_connections(workers.get())
                .max_idle_connections_per_host(workers.get());
        }
        let agent = config.build().new_agent();
        Ok(Self {
            base: base.trim_end_matches('/').to_string(),
            agent,
            hosted,
            token,
            xorb: None,
        })
    }
}

/// Retry idempotent requests after brief transport or server failures.
fn retry<T>(mut request: impl FnMut() -> Result<T, ureq::Error>) -> Result<T, ureq::Error> {
    for delay in [100, 200, 400] {
        match request() {
            Err(
                ureq::Error::StatusCode(500..=599)
                | ureq::Error::Io(_)
                | ureq::Error::Timeout(_)
                | ureq::Error::HostNotFound
                | ureq::Error::ConnectionFailed,
            ) => thread::sleep(Duration::from_millis(delay)),
            result => return result,
        }
    }
    request()
}

fn error(message: impl Into<String>) -> Error {
    Error::Io {
        source: io::Error::other(message.into()),
    }
}

impl HttpCas {
    fn url(&self, key: &Cid) -> std::result::Result<String, Error> {
        let key = key.raw_blake3().ok_or(Error::Mismatch)?;
        let suffix = if let Some((cid, manifest)) = self.xorb {
            if key != cid {
                return Err(Error::Mismatch);
            }
            format!("xorb/blobs/{manifest}")
        } else if self.hosted {
            key.to_string()
        } else {
            digest_path(&key)
        };
        Ok(format!("{}/{}", self.base, suffix))
    }
    fn get_request(&self, url: String) -> ureq::RequestBuilder<ureq::typestate::WithoutBody> {
        self.authorize(self.agent.get(url))
    }

    fn authorize<B>(&self, request: ureq::RequestBuilder<B>) -> ureq::RequestBuilder<B> {
        match &self.token {
            Some(token) => request.header("Authorization", format!("Bearer {token}")),
            None => request,
        }
    }
}

impl Get for HttpCas {
    fn get_unchecked(&self, key: &Cid) -> std::result::Result<Option<Bytes>, Error> {
        let url = self.url(key)?;
        let result = retry(|| {
            let mut response = self.get_request(url.clone()).call()?;
            if response.status() != 200 {
                return Err(ureq::Error::StatusCode(response.status().as_u16()));
            }
            response
                .body_mut()
                .with_config()
                .limit(1024 * 1024 * 1024)
                .read_to_vec()
        });
        match result {
            Ok(bytes) => Ok(Some(bytes.into())),
            Err(ureq::Error::StatusCode(404)) => Ok(None),
            Err(err) => Err(error(format!("CAS GET failed: {err}"))),
        }
    }

    fn size_unchecked(&self, key: &Cid) -> std::result::Result<Option<u64>, Error> {
        let url = self.url(key)?;
        let response = retry(|| self.authorize(self.agent.head(&url)).call());
        match response {
            Ok(response) if response.status() == 200 => response
                .headers()
                .get("content-length")
                .and_then(|v| v.to_str().ok())
                .and_then(|v| v.parse().ok())
                .map(Some)
                .ok_or_else(|| error("invalid CAS Content-Length")),
            Err(ureq::Error::StatusCode(404)) => Ok(None),
            response => Err(error(format!(
                "unexpected CAS HEAD result: {:?}",
                response.map(|r| r.status())
            ))),
        }
    }

    fn get_range_unchecked(
        &self,
        key: &Cid,
        start: u64,
        len: u64,
    ) -> std::result::Result<Option<Bytes>, Error> {
        let Some(size) = self.size_unchecked(key)? else {
            return Ok(None);
        };
        let len = len.min(size.saturating_sub(start));
        if len == 0 {
            return Ok(Some(Bytes::default()));
        }
        let end = start + len - 1;
        let mut response = self
            .get_request(self.url(key)?)
            .header("Range", format!("bytes={start}-{end}"))
            .call()
            .map_err(|e| error(e.to_string()))?;
        let expected = format!("bytes {start}-{end}/{size}");
        if response.status() != 206
            || response
                .headers()
                .get("content-range")
                .and_then(|v| v.to_str().ok())
                != Some(&expected)
        {
            return Err(error("public edge returned an invalid Content-Range"));
        }
        let bytes = response
            .body_mut()
            .with_config()
            .limit(len)
            .read_to_vec()
            .map_err(|e| error(e.to_string()))?;
        if bytes.len() as u64 != len {
            return Err(error("public edge returned a short range"));
        }
        Ok(Some(bytes.into()))
    }
}

impl Put for HttpCas {
    fn put(&self, bytes: Bytes) -> std::result::Result<Cid, Error> {
        if !self.hosted || self.xorb.is_some() {
            return Err(error("public edge is read-only"));
        }
        let cid = covalence_lib_cid::Blake3::of(&bytes).into();
        let url = self.url(&cid)?;
        let response = retry(|| {
            self.authorize(self.agent.put(&url))
                .header("Content-Type", "application/octet-stream")
                .send(bytes.as_ref())
        })
        .map_err(|e| error(e.to_string()))?;
        if !response.status().is_success() {
            return Err(error(format!(
                "unexpected Hosted CAS PUT status {}",
                response.status()
            )));
        }
        Ok(cid)
    }
}

impl AsyncGet for HttpCas {
    fn aget_unchecked<'a>(&'a self, key: &'a Cid) -> CasFuture<'a, Option<Bytes>> {
        ready(self.get_unchecked(key))
    }

    fn asize_unchecked<'a>(&'a self, key: &'a Cid) -> CasFuture<'a, Option<u64>> {
        ready(self.size_unchecked(key))
    }

    fn aget_range_unchecked<'a>(
        &'a self,
        key: &'a Cid,
        start: u64,
        len: u64,
    ) -> CasFuture<'a, Option<Bytes>> {
        ready(self.get_range_unchecked(key, start, len))
    }
}

impl AsyncPut for HttpCas {
    fn aput(&self, bytes: Bytes) -> CasFuture<'_, Cid> {
        ready(self.put(bytes))
    }
}

impl Cas for HttpCas {}

pub fn collection_blocks(ref_url: &str) -> Result<Arc<dyn Cas>> {
    open(&collection_base(ref_url)?, true)
}

fn collection_base(ref_url: &str) -> Result<String> {
    let Some((collection, name)) = ref_url.rsplit_once("/refs/") else {
        bail!("expected a collection ref URL ending in /refs/<ref>");
    };
    if name.is_empty() || name.contains(['/', '?', '#']) {
        bail!("invalid collection ref name in URL");
    }
    if collection
        .rsplit_once("/namespaces/")
        .is_some_and(|(_, slug)| !slug.is_empty() && !slug.contains(['/', '?', '#']))
    {
        Ok(collection.to_owned())
    } else {
        Ok(format!("{collection}/blocks"))
    }
}

pub fn write_ref(url: &str, target: Link, revision: Option<&str>) -> Result<()> {
    let http = HttpCas::open(url, true)?;
    let cid = target
        .raw_blake3()
        .ok_or_else(|| miette::miette!("expected BLAKE3 ref target"))?;
    let request = http
        .authorize(http.agent.put(url))
        .header("Content-Type", "application/json");
    let request = if let Some(revision) = revision {
        if revision.is_empty()
            || !revision
                .bytes()
                .all(|b| b.is_ascii_graphic() && !matches!(b, b'"' | b'\\'))
        {
            bail!("invalid revision");
        }
        request.header("If-Match", format!("\"{revision}\""))
    } else {
        request.header("If-None-Match", "*")
    };
    let body = serde_json::json!({"cid": cid.to_string()}).to_string();
    let response = request.send(body.as_bytes()).into_diagnostic()?;
    if !response.status().is_success() {
        bail!("unexpected ref update status {}", response.status());
    }
    Ok(())
}

pub fn upload_car(endpoint: &str, source: &dyn Cas, snapshot: super::schema::Link) -> Result<()> {
    use miette::IntoDiagnostic;
    let http = HttpCas::open(endpoint, true)?;
    let file = tempfile::tempfile().into_diagnostic()?;
    let mut car =
        covalence_cas_car::export_closure_to(source, &[snapshot.into()], &Default::default(), file)
            .into_diagnostic()?;
    let size = car.metadata().into_diagnostic()?.len();
    std::io::Seek::rewind(&mut car).into_diagnostic()?;
    let url = format!("{}/car", http.base);
    let request = http
        .agent
        .post(url)
        .header("Content-Type", "application/vnd.ipld.car")
        .header("Content-Length", size.to_string());
    let request = match http.token {
        Some(token) => request.header("Authorization", format!("Bearer {token}")),
        None => request,
    };
    let response = request
        .send(ureq::SendBody::from_reader(&mut car))
        .into_diagnostic()?;
    if !response.status().is_success() {
        bail!("unexpected CAR upload status {}", response.status());
    }
    Ok(())
}

pub fn download_car(endpoint: &str, snapshot: super::schema::Link) -> Result<Arc<dyn Cas>> {
    use miette::IntoDiagnostic;
    let http = HttpCas::open(endpoint, true)?;
    let url = format!("{}/car/{snapshot}", http.base);
    let mut response = http.get_request(url).call().into_diagnostic()?;
    if response.status() != 200 {
        bail!("unexpected CAR download status {}", response.status());
    }
    let store = Arc::new(covalence_cas_memory::MemoryCas::default());
    let report = covalence_cas_car::import_car(
        store.as_ref(),
        response.body_mut().as_reader(),
        &Default::default(),
    )
    .into_diagnostic()?;
    if report.version != 2 || report.roots.as_slice() != [snapshot.into()] {
        bail!("CAR root or version does not match the request");
    }
    Ok(store)
}

/// The CID a Hosted CAS ref stores for a BLAKE3 target: the raw (0x55) CIDv1 of the same digest,
/// whatever codec the target names (`pack-site` prints a site record's DRISL CID, 0x71). The
/// gateway reports it as `x-cas-release` and serves the release under `/_cas/releases/<it>/`.
pub fn ref_cid(target: &Cid) -> Result<Blake3> {
    if !matches!(target.format(), Format::BLAKE3 | Format::DRISL_BLAKE3) {
        bail!("expected a raw or DRISL BLAKE3 CID");
    }
    target
        .raw_blake3()
        .ok_or_else(|| miette!("expected a raw or DRISL BLAKE3 CID"))
}

/// How `publish_site` moves a Hosted CAS ref to the site.
pub struct RefSwap<'a> {
    /// The ref's full URL, ending in /refs/<name>
    pub url: &'a str,
    /// The expected revision; with neither it nor `cas_current`, the ref is created
    pub revision: Option<&'a str>,
    /// Compare-and-swap against the ref's current revision, or create it if absent
    pub cas_current: bool,
    /// Read the ref back after the swap (see `verify_ref`)
    pub verify: bool,
}

/// Upload the verified closure of the site record `target`, swap the ref to it, and (with
/// `swap.verify`) read the ref back: it must then name the record's raw BLAKE3 CID, which is
/// returned. A ref that already names the record is not written again.
pub fn publish_site(
    source: Arc<dyn Cas>,
    target: Link,
    endpoint: &str,
    swap: RefSwap<'_>,
    concurrency: NonZeroUsize,
) -> Result<Blake3> {
    let RefSwap {
        url: ref_url,
        revision,
        cas_current,
        verify,
    } = swap;
    let expected = ref_cid(&target.into())?;
    let destination = HttpCas::open_with_pool(endpoint, true, Some(concurrency))?;
    // When the ref lives in the upload namespace, let HEAD, PUT and the
    // verifying GET reuse the same connections instead of alternating pools.
    let base = collection_base(ref_url)?;
    let collection = if base == destination.base {
        &destination
    } else {
        &HttpCas::open_with_pool(&base, true, Some(concurrency))?
    };
    let blocks = verify::site_closure(source.clone(), target)?;
    let current = if cas_current {
        read_ref_state(ref_url)?
    } else {
        None
    };
    let unchanged = current
        .as_ref()
        .is_some_and(|(cid, _)| cid.digest() == target.digest());
    let revision = match &current {
        Some((_, etag)) if !unchanged => {
            let etag = etag
                .as_deref()
                .ok_or_else(|| miette!("ref response is missing an ETag"))?;
            let etag = etag.strip_prefix("W/").unwrap_or(etag);
            Some(
                etag.strip_prefix('"')
                    .and_then(|etag| etag.strip_suffix('"'))
                    .ok_or_else(|| miette!("invalid ref ETag"))?,
            )
        }
        _ => revision,
    };

    let workers = concurrency.get().min(blocks.len());
    let pending = Mutex::new(blocks.into_iter().collect::<Vec<_>>());
    // Each worker checks and transfers one block at a time. Read it back from
    // the ref's collection, including blocks that already existed there.
    thread::scope(|scope| -> Result<()> {
        let workers: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| -> Result<()> {
                    for cid in std::iter::from_fn(|| pending.lock().unwrap().pop()) {
                        publish_block(source.as_ref(), &destination, collection, cid)
                            .wrap_err_with(|| format!("publish site block {cid}"))
                            .inspect_err(|_| pending.lock().unwrap().clear())?;
                    }
                    Ok(())
                })
            })
            .collect();
        for worker in workers {
            worker.join().expect("site upload worker panicked")?;
        }
        Ok(())
    })?;
    if !unchanged {
        write_ref(ref_url, target, revision)?;
    }
    if verify {
        verify_ref(ref_url, expected, !unchanged)?;
    }
    Ok(expected)
}

/// Read the ref back (bypassing HTTP caches) until it names `expected`; a control plane that
/// answers from a replica may lag the write by a moment. After a write it must be the raw CID that
/// was written, exactly; a ref this run left unchanged may name the same digest as DRISL.
fn verify_ref(url: &str, expected: Blake3, written: bool) -> Result<()> {
    let mut found = None;
    for delay in [0, 200, 400, 800, 1600] {
        thread::sleep(Duration::from_millis(delay));
        let current = read_ref_cid(url, true)?.map(|(cid, _)| cid);
        let named = current.as_ref().is_some_and(|cid| {
            cid.raw_blake3() == Some(expected) && (!written || cid.format() == Format::BLAKE3)
        });
        if named {
            return Ok(());
        }
        found = current;
    }
    let found = found.map_or_else(|| "no CID (404)".to_owned(), |cid| cid.to_string());
    bail!("the ref {url} names {found} after the swap, not the site's raw BLAKE3 CID {expected}")
}

fn publish_block(
    source: &dyn Cas,
    destination: &HttpCas,
    collection: &dyn Cas,
    cid: Blake3,
) -> Result<()> {
    let cid = cid.into();
    if destination
        .size_unchecked(&cid)
        .into_diagnostic()?
        .is_none()
    {
        let block = source
            .get_fact(&cid)
            .into_diagnostic()?
            .ok_or_else(|| miette!("missing local block"))?;
        destination.put(block.bytes().clone()).into_diagnostic()?;
    }
    if collection.get_fact(&cid).into_diagnostic()?.is_none() {
        bail!("block is not readable from the ref's collection");
    }
    Ok(())
}

pub fn read_ref(url: &str) -> Result<Link> {
    let (cid, _) = read_ref_state(url)?.ok_or_else(|| miette!("ref not found (404)"))?;
    Link::new(Format::DRISL_BLAKE3, cid.digest()).into_diagnostic()
}

fn read_ref_state(url: &str) -> Result<Option<(Blake3, Option<String>)>> {
    read_ref_cid(url, false)?
        .map(|(cid, etag)| Ok((ref_cid(&cid)?, etag)))
        .transpose()
}

/// The CID a ref names, as written (raw or DRISL BLAKE3), and its ETag; `None` for 404. `fresh`
/// asks every cache on the way for a current answer.
fn read_ref_cid(url: &str, fresh: bool) -> Result<Option<(Cid, Option<String>)>> {
    let http = HttpCas::open(url, true)?;
    let request = || {
        let request = http.get_request(url.to_owned());
        if fresh {
            request.header("Cache-Control", "no-cache").call()
        } else {
            request.call()
        }
    };
    let mut response = match retry(request) {
        Err(ureq::Error::StatusCode(404)) => return Ok(None),
        result => result.into_diagnostic()?,
    };
    if response.status() != 200 {
        bail!("unexpected ref read status {}", response.status());
    }
    let etag = response
        .headers()
        .get("etag")
        .map(|value| value.to_str().map(str::to_owned))
        .transpose()
        .into_diagnostic()?;
    #[derive(serde::Deserialize)]
    struct Ref {
        cid: String,
    }
    let body = response
        .body_mut()
        .with_config()
        .limit(64 * 1024)
        .read_to_vec()
        .into_diagnostic()?;
    let reference: Ref = serde_json::from_slice(&body).into_diagnostic()?;
    let cid: Cid = reference.cid.parse().into_diagnostic()?;
    if !matches!(cid.format(), Format::BLAKE3 | Format::DRISL_BLAKE3) {
        bail!("expected raw or DRISL BLAKE3 ref target");
    }
    Ok(Some((cid, etag)))
}

pub fn xorb_reader(
    endpoint: &str,
    cid: Blake3,
    manifest: super::schema::Link,
) -> Result<Arc<dyn Cas>> {
    let mut http = HttpCas::open(endpoint, true)?;
    http.xorb = Some((cid, manifest));
    Ok(Arc::new(http))
}

pub fn upload_xorb(endpoint: &str, cas: &dyn Cas, manifest: super::schema::Link) -> Result<()> {
    use miette::IntoDiagnostic;
    let mut http = HttpCas::open(endpoint, true)?;
    let blob = covalence_cas_xorb::XorbStore::open(cas, &manifest.into()).into_diagnostic()?;
    if blob.manifest().total_bytes() > 256 * 1024 * 1024 {
        bail!(
            "Hosted logical Xorb upload is limited to 256 MiB. Publish portable blocks without --xorb-endpoint and read ranges from the Xorb closure"
        );
    }
    let mut file = tempfile::tempfile().into_diagnostic()?;
    let size = blob.write_to(&mut file).into_diagnostic()?;
    std::io::Seek::rewind(&mut file).into_diagnostic()?;
    let url = format!("{}/xorb/blobs", http.base);
    let request = http
        .agent
        .post(url)
        .header("Content-Type", "application/octet-stream")
        .header("Content-Length", size.to_string());
    let request = match &http.token {
        Some(token) => request.header("Authorization", format!("Bearer {token}")),
        None => request,
    };
    let response = request
        .send(ureq::SendBody::from_reader(&mut file))
        .into_diagnostic()?;
    if !response.status().is_success() {
        bail!("unexpected Xorb upload status {}", response.status());
    }
    let cid = blob.manifest().blob_cid();
    http.xorb = Some((cid, manifest));
    if http.size_unchecked(&cid.into()).into_diagnostic()? != Some(size) {
        bail!("Hosted Xorb upload did not expose the original manifest {manifest}");
    }
    Ok(())
}

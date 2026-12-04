use std::{io, sync::Arc};

use covalence_cas_trait::{AsyncGet, AsyncPut, Cas, CasFuture, Error, Get, Put, ready};
use covalence_lib_cid::{Blake3, Cid};
use covalence_lib_data::Bytes;
use miette::{Result, bail};

use super::store::digest_path;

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
        let agent = ureq::Agent::config_builder()
            .max_redirects(0)
            .timeout_global(Some(std::time::Duration::from_secs(60)))
            .build()
            .new_agent();
        Ok(Self {
            base: base.trim_end_matches('/').to_string(),
            agent,
            hosted,
            token,
            xorb: None,
        })
    }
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
        let request = self.agent.get(url);
        match &self.token {
            Some(token) => request.header("Authorization", format!("Bearer {token}")),
            None => request,
        }
    }
}

impl Get for HttpCas {
    fn get_unchecked(&self, key: &Cid) -> std::result::Result<Option<Bytes>, Error> {
        match self.get_request(self.url(key)?).call() {
            Ok(mut response) if response.status() == 200 => response
                .body_mut()
                .with_config()
                .limit(1024 * 1024 * 1024)
                .read_to_vec()
                .map(|v| Some(v.into()))
                .map_err(|e| error(e.to_string())),
            Err(ureq::Error::StatusCode(404)) => Ok(None),
            response => Err(error(format!(
                "unexpected CAS GET result: {:?}",
                response.map(|r| r.status())
            ))),
        }
    }

    fn size_unchecked(&self, key: &Cid) -> std::result::Result<Option<u64>, Error> {
        let request = self.agent.head(self.url(key)?);
        let response = match &self.token {
            Some(token) => request
                .header("Authorization", format!("Bearer {token}"))
                .call(),
            None => request.call(),
        };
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
        let request = self
            .agent
            .put(self.url(&cid)?)
            .header("Content-Type", "application/octet-stream");
        let request = match &self.token {
            Some(token) => request.header("Authorization", format!("Bearer {token}")),
            None => request,
        };
        let response = request
            .send(bytes.as_ref())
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
    let Some((collection, name)) = ref_url.rsplit_once("/refs/") else {
        bail!("expected a collection ref URL ending in /refs/<ref>");
    };
    if name.is_empty() || name.contains(['/', '?', '#']) {
        bail!("invalid collection ref name in URL");
    }
    open(&format!("{collection}/blocks"), true)
}

pub fn write_ref(url: &str, snapshot: super::schema::Link, revision: Option<&str>) -> Result<()> {
    use miette::IntoDiagnostic;
    let token = std::env::var("SIL_CAS_TOKEN").ok();
    if !(url.starts_with("https://") || url.starts_with("http://") && token.is_none()) {
        bail!("ref update requires an HTTP(S) URL and HTTPS for bearer authentication");
    }
    let cid = snapshot
        .raw_blake3()
        .ok_or_else(|| miette::miette!("expected BLAKE3 snapshot"))?;
    let agent = ureq::Agent::config_builder()
        .max_redirects(0)
        .timeout_global(Some(std::time::Duration::from_secs(60)))
        .build()
        .new_agent();
    let request = agent.put(url).header("Content-Type", "application/json");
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
    let request = match token {
        Some(token) => request.header("Authorization", format!("Bearer {token}")),
        None => request,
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

pub fn read_ref(url: &str) -> Result<super::schema::Link> {
    use covalence_lib_cid::{Blake3, Format};
    use miette::IntoDiagnostic;

    let http = HttpCas::open(url, true)?;
    let mut response = http.get_request(url.to_owned()).call().into_diagnostic()?;
    if response.status() != 200 {
        bail!("unexpected ref read status {}", response.status());
    }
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
    let cid: Blake3 = reference.cid.parse().into_diagnostic()?;
    super::schema::Link::new(Format::DRISL_BLAKE3, cid.digest()).into_diagnostic()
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

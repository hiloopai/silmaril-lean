//! The `cas-v1` bucket on Cloudflare R2: configuration, credentials and the
//! HEAD/PUT/GET client (ureq, signed with [`super::sigv4`]).
//!
//! Configuration lookup: environment variables first, then
//! `~/.config/silmaril/cas.env` (override path with `SILMARIL_CAS_CREDENTIALS`;
//! honours `XDG_CONFIG_HOME`), then built-in defaults where available:
//! - `SILMARIL_CAS_ENDPOINT` (required for legacy network operations),
//! - `SILMARIL_CAS_BUCKET` (default `cas-v1`),
//! - `SILMARIL_CAS_REGION` (default `auto`),
//! - credentials: `SILMARIL_CAS_KEY=<access-key-id>:<secret>`, or
//!   `SILMARIL_CAS_ACCESS_KEY_ID` + `SILMARIL_CAS_SECRET_ACCESS_KEY`, or as a
//!   last resort `SILMARIL_CAS_API_TOKEN` + `SILMARIL_CAS_TOKEN_ID` (secret =
//!   SHA-256 hex of the token).
//!
//! URLs are path-style: `<endpoint>/<bucket>/blake3/<base32 digest>/bytes`.
//! The store is keyed by the BLAKE3 digest alone ([`Cid::object_key`]): it
//! knows nothing of codecs, so the same bytes are one object however they
//! are interpreted.

use super::cid::Cid;
use super::sigv4::{self, Credentials};
use miette::{Result, bail, miette};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::PathBuf;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const DEFAULT_BUCKET: &str = "cas-v1";
pub const DEFAULT_REGION: &str = "auto";

/// Largest object body read by [`Client::get`] (5 GB, R2's single-PUT limit).
const MAX_BODY: u64 = 5_000_000_000;
/// Retries after the first attempt for transient failures.
const RETRIES: u32 = 3;
/// SHA-256 of the empty payload.
const EMPTY_SHA256: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

#[derive(Debug, Clone)]
pub struct Config {
    pub endpoint: String,
    pub bucket: String,
    pub region: String,
    pub creds: Option<Credentials>,
    /// Human-readable, e.g. `environment` or `credentials file <path>`.
    pub creds_source: String,
}

/// Parses `KEY=VALUE` lines (optionally prefixed by `export`, `#` comments,
/// surrounding quotes stripped).
pub(crate) fn parse_env_file(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .filter_map(|line| {
            let line = line.strip_prefix("export ").unwrap_or(line);
            let (k, v) = line.split_once('=')?;
            let v = v.trim().trim_matches(|c| c == '"' || c == '\'');
            Some((k.trim().to_owned(), v.to_owned()))
        })
        .collect()
}

/// `~/.config/silmaril/cas.env`, or `SILMARIL_CAS_CREDENTIALS`.
pub fn credentials_path() -> Option<PathBuf> {
    credentials_path_from(&|name| std::env::var_os(name))
}

/// [`credentials_path`] with an explicit environment (for tests).
pub(crate) fn credentials_path_from(env: &dyn Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
    let nonempty = |name: &str| env(name).filter(|v| !v.is_empty());
    if let Some(path) = nonempty("SILMARIL_CAS_CREDENTIALS") {
        return Some(PathBuf::from(path));
    }
    let config = nonempty("XDG_CONFIG_HOME")
        .map(PathBuf::from)
        .or_else(|| nonempty("HOME").map(|home| PathBuf::from(home).join(".config")))?;
    Some(config.join("silmaril/cas.env"))
}

impl Config {
    pub fn load() -> Result<Self> {
        let config = Self::load_for_scrub();
        config.require_endpoint()?;
        Ok(config)
    }

    /// Loads local credentials as scrub inputs without requiring a remote endpoint.
    pub(crate) fn load_for_scrub() -> Self {
        let path = credentials_path();
        let file = path
            .as_ref()
            .filter(|path| path.is_file())
            .and_then(|p| std::fs::read_to_string(p).ok())
            .map(|text| parse_env_file(&text))
            .unwrap_or_default();
        let label = path.map_or_else(
            || "credentials file".to_owned(),
            |p| format!("credentials file {}", p.display()),
        );
        Self::from_vars(&|name| std::env::var(name).ok(), &file, &label)
    }

    /// Like `load`, but from explicit variable maps (for tests).
    pub fn from_vars(
        env: &dyn Fn(&str) -> Option<String>,
        file: &std::collections::BTreeMap<String, String>,
        file_label: &str,
    ) -> Self {
        let lookup = |name: &str| -> Option<(String, String)> {
            env(name)
                .filter(|v| !v.trim().is_empty())
                .map(|v| (v.trim().to_owned(), "environment".to_owned()))
                .or_else(|| {
                    file.get(name)
                        .filter(|v| !v.trim().is_empty())
                        .map(|v| (v.trim().to_owned(), file_label.to_owned()))
                })
        };
        let value =
            |name: &str, default: &str| lookup(name).map_or_else(|| default.to_owned(), |v| v.0);
        let combined = || {
            let (v, src) = lookup("SILMARIL_CAS_KEY")?;
            let (id, secret) = v.split_once(':')?;
            (!id.is_empty() && !secret.is_empty()).then(|| {
                (
                    Credentials {
                        access_key_id: id.to_owned(),
                        secret_access_key: secret.to_owned(),
                    },
                    src,
                )
            })
        };
        let split = || {
            let (id, src) = lookup("SILMARIL_CAS_ACCESS_KEY_ID")?;
            let (secret, _) = lookup("SILMARIL_CAS_SECRET_ACCESS_KEY")?;
            Some((
                Credentials {
                    access_key_id: id,
                    secret_access_key: secret,
                },
                src,
            ))
        };
        let token = || {
            let (token, src) = lookup("SILMARIL_CAS_API_TOKEN")?;
            let (id, _) = lookup("SILMARIL_CAS_TOKEN_ID")?;
            Some((
                Credentials {
                    access_key_id: id,
                    secret_access_key: sigv4::r2_secret_from_token(&token),
                },
                src,
            ))
        };
        let (creds, creds_source) = match combined().or_else(split).or_else(token) {
            Some((c, src)) => (Some(c), src),
            None => (None, "none".to_owned()),
        };
        Self {
            endpoint: value("SILMARIL_CAS_ENDPOINT", "")
                .trim_end_matches('/')
                .to_owned(),
            bucket: value("SILMARIL_CAS_BUCKET", DEFAULT_BUCKET)
                .trim_matches('/')
                .to_owned(),
            region: value("SILMARIL_CAS_REGION", DEFAULT_REGION),
            creds,
            creds_source,
        }
    }

    fn require_endpoint(&self) -> Result<()> {
        if self.endpoint.trim().is_empty() {
            bail!(
                "no CAS endpoint: set SILMARIL_CAS_ENDPOINT in the environment or in ~/.config/silmaril/cas.env"
            );
        }
        Ok(())
    }

    pub fn require_creds(&self) -> Result<&Credentials> {
        self.creds.as_ref().ok_or_else(|| {
            miette!(
                "no CAS key: run `trace-archive cas login`, or set SILMARIL_CAS_KEY=<id>:<secret> \
                 (or SILMARIL_CAS_ACCESS_KEY_ID / SILMARIL_CAS_SECRET_ACCESS_KEY), \
                 or put them in ~/.config/silmaril/cas.env"
            )
        })
    }

    #[allow(dead_code)] // library API; so far used only by tests
    pub fn url(&self, cid: &Cid) -> String {
        format!("{}{}", self.endpoint, self.object_path(cid))
    }

    /// The bucket-relative request path `/<bucket>/blake3/<digest>/bytes`
    /// (base32 characters
    /// need no URI encoding).
    fn object_path(&self, cid: &Cid) -> String {
        format!("/{}/{}", self.bucket, cid.object_key())
    }

    /// The endpoint split into `scheme://host[:port]` and any path prefix
    /// (usually empty).
    fn split_endpoint(&self) -> Result<(&str, &str, &str)> {
        self.require_endpoint()?;
        let rest = self
            .endpoint
            .strip_prefix("https://")
            .or_else(|| self.endpoint.strip_prefix("http://"))
            .ok_or_else(|| {
                miette!(
                    "CAS endpoint must start with https:// or http://: {}",
                    self.endpoint
                )
            })?;
        let scheme_len = self.endpoint.len() - rest.len();
        let host_end = rest.find('/').unwrap_or(rest.len());
        let host = &rest[..host_end];
        if host.is_empty() {
            bail!("CAS endpoint has no host: {}", self.endpoint);
        }
        let origin = &self.endpoint[..scheme_len + host_end];
        Ok((origin, host, &rest[host_end..]))
    }

    /// The host (with port, if any) of the endpoint, as signed.
    fn host(&self) -> Result<&str> {
        Ok(self.split_endpoint()?.1)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Method {
    Head,
    Get,
    Put,
}

impl Method {
    fn as_str(self) -> &'static str {
        match self {
            Method::Head => "HEAD",
            Method::Get => "GET",
            Method::Put => "PUT",
        }
    }
}

/// One HTTP exchange's outcome.
struct Reply {
    status: u16,
    body: Option<Vec<u8>>,
    etag: Option<String>,
}

/// A signed client. Timeouts: 30 s connect, generous read for large bodies.
/// Retries transient failures (connection errors, 5xx, 429) up to 3 times with
/// backoff.
pub struct Client {
    config: Config,
    creds: Credentials,
    agent: ureq::Agent,
}

/// Lowercase hex SHA-256.
fn sha256_hex(bytes: &[u8]) -> String {
    data_encoding::HEXLOWER.encode(&Sha256::digest(bytes))
}

/// Whether a status should be retried.
fn transient_status(status: u16) -> bool {
    status == 429 || (500..600).contains(&status)
}

/// Whether a transport error should be retried.
fn transient_error(error: &ureq::Error) -> bool {
    !matches!(
        error,
        ureq::Error::BadUri(_) | ureq::Error::BodyExceedsLimit(_) | ureq::Error::InvalidProxyUrl
    )
}

/// The backoff before retry `attempt` (1-based): 0.5 s, 1 s, 2 s, ….
fn backoff(attempt: u32) -> Duration {
    Duration::from_millis(500u64 << attempt.saturating_sub(1).min(6))
}

impl Client {
    pub fn new(config: Config) -> Result<Self> {
        config.split_endpoint()?;
        let creds = config.require_creds()?.clone();
        let agent: ureq::Agent = ureq::Agent::config_builder()
            .http_status_as_error(false)
            .max_redirects(0)
            .timeout_connect(Some(Duration::from_secs(30)))
            .timeout_recv_response(Some(Duration::from_secs(120)))
            .timeout_send_body(Some(Duration::from_secs(3600)))
            .timeout_recv_body(Some(Duration::from_secs(3600)))
            .user_agent(concat!("sil-cas/", env!("CARGO_PKG_VERSION")))
            .build()
            .into();
        Ok(Self {
            config,
            creds,
            agent,
        })
    }

    /// The headers for one request: `authorization`, `x-amz-content-sha256`
    /// and `x-amz-date` (`host`, also signed, is set by ureq from the URL).
    fn signed_headers(
        &self,
        method: Method,
        path: &str,
        payload_sha256_hex: &str,
    ) -> Result<Vec<(String, String)>> {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        let date = sigv4::amz_date(now);
        let headers = [
            ("x-amz-content-sha256", payload_sha256_hex),
            ("x-amz-date", date.as_str()),
        ];
        let req = sigv4::Request {
            method: method.as_str(),
            host: self.config.host()?,
            path,
            query: "",
            headers: &headers,
            payload_sha256_hex,
        };
        let auth = sigv4::authorization(&self.creds, &self.config.region, "s3", &req, &date, true);
        Ok(vec![
            ("authorization".to_owned(), auth),
            (
                "x-amz-content-sha256".to_owned(),
                payload_sha256_hex.to_owned(),
            ),
            ("x-amz-date".to_owned(), date),
        ])
    }

    /// One attempt at `origin + path`: the status and, when `want_body` and
    /// the status is 200, the whole body.
    #[allow(clippy::too_many_arguments)]
    fn attempt(
        &self,
        method: Method,
        origin: &str,
        path: &str,
        body: &[u8],
        payload_hash: &str,
        want_body: bool,
        extra: &[(&str, &str)],
    ) -> Result<Reply, ureq::Error> {
        let url = format!("{origin}{path}");
        let mut headers = self
            .signed_headers(method, path, payload_hash)
            .map_err(|e| ureq::Error::BadUri(e.to_string()))?;
        // Unsigned extra headers (e.g. conditional-request preconditions).
        headers.extend(
            extra
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned())),
        );
        let response = match method {
            Method::Head => headers
                .iter()
                .fold(self.agent.head(&url), |r, (k, v)| r.header(k, v))
                .call(),
            Method::Get => headers
                .iter()
                .fold(self.agent.get(&url), |r, (k, v)| r.header(k, v))
                .call(),
            Method::Put => headers
                .iter()
                .fold(self.agent.put(&url), |r, (k, v)| r.header(k, v))
                .header("content-type", "application/octet-stream")
                .send(body),
        }?;
        let status = response.status().as_u16();
        let etag = response
            .headers()
            .get("etag")
            .and_then(|v| v.to_str().ok())
            .map(str::to_owned);
        let body = if want_body && status == 200 {
            let mut body = response.into_body();
            Some(body.with_config().limit(MAX_BODY).read_to_vec()?)
        } else {
            None
        };
        Ok(Reply { status, body, etag })
    }

    /// Runs a request for a bucket-relative path (`/<bucket>/…`) with
    /// retries on transient failures.
    fn request(
        &self,
        method: Method,
        key_path: &str,
        body: &[u8],
        want_body: bool,
    ) -> Result<(u16, Option<Vec<u8>>)> {
        self.request_with(method, key_path, body, want_body, &[])
            .map(|r| (r.status, r.body))
    }

    /// [`Self::request`] with extra unsigned headers, returning the ETag too.
    fn request_with(
        &self,
        method: Method,
        key_path: &str,
        body: &[u8],
        want_body: bool,
        extra: &[(&str, &str)],
    ) -> Result<Reply> {
        let (origin, _, base) = self.config.split_endpoint()?;
        let path = format!("{base}{key_path}");
        let payload_hash = if body.is_empty() {
            EMPTY_SHA256.to_owned()
        } else {
            sha256_hex(body)
        };
        let mut attempt = 0;
        loop {
            let result = self.attempt(method, origin, &path, body, &payload_hash, want_body, extra);
            let retry = match &result {
                Ok(reply) => transient_status(reply.status),
                Err(error) => transient_error(error),
            };
            if retry && attempt < RETRIES {
                attempt += 1;
                std::thread::sleep(backoff(attempt));
                continue;
            }
            return result.map_err(|error| {
                miette!(
                    "{} {origin}{path} failed after {} attempt(s): {error}",
                    method.as_str(),
                    attempt + 1
                )
            });
        }
    }

    /// HEAD: Ok(true) on 200, Ok(false) on 404, error (with the status) otherwise.
    pub fn exists(&self, cid: &Cid) -> Result<bool> {
        match self
            .request(Method::Head, &self.config.object_path(cid), &[], false)?
            .0
        {
            200 => Ok(true),
            404 => Ok(false),
            status => Err(miette!("HEAD {cid} failed: HTTP {status}")),
        }
    }

    /// PUT the bytes (content type `application/octet-stream`).
    pub fn put(&self, cid: &Cid, bytes: &[u8]) -> Result<()> {
        match self
            .request(Method::Put, &self.config.object_path(cid), bytes, false)?
            .0
        {
            200 | 201 | 204 => Ok(()),
            status => Err(miette!("PUT {cid} failed: HTTP {status}")),
        }
    }

    /// GET; Ok(None) on 404.
    pub fn get(&self, cid: &Cid) -> Result<Option<Vec<u8>>> {
        match self.request(Method::Get, &self.config.object_path(cid), &[], true)? {
            (200, Some(bytes)) => Ok(Some(bytes)),
            (404, _) => Ok(None),
            (status, _) => Err(miette!("GET {cid} failed: HTTP {status}")),
        }
    }

    /// The request path of a named (non-CID) object such as `traces/index.db`.
    fn named_path(&self, key: &str) -> String {
        let key: Vec<String> = key.split('/').map(|s| sigv4::uri_encode(s, true)).collect();
        format!("/{}/{}", self.config.bucket, key.join("/"))
    }

    /// GET a named object with its ETag; Ok(None) on 404.
    pub fn get_named(&self, key: &str) -> Result<Option<(Vec<u8>, String)>> {
        let reply = self.request_with(Method::Get, &self.named_path(key), &[], true, &[])?;
        match reply {
            Reply {
                status: 200,
                body: Some(bytes),
                etag: Some(etag),
            } => Ok(Some((bytes, etag))),
            Reply {
                status: 200,
                etag: None,
                ..
            } => Err(miette!("GET {key}: no ETag in the response")),
            Reply { status: 404, .. } => Ok(None),
            Reply { status, .. } => Err(miette!("GET {key} failed: HTTP {status}")),
        }
    }

    /// Conditional PUT of a named object: only if its ETag is still
    /// `expected`, or, with `None`, only if it does not exist yet. Ok(true)
    /// when written, Ok(false) when the precondition failed (HTTP 412, or a
    /// 409 from a concurrent conditional write).
    pub fn put_named_if(&self, key: &str, bytes: &[u8], expected: Option<&str>) -> Result<bool> {
        let precondition = match expected {
            Some(etag) => ("if-match", etag),
            None => ("if-none-match", "*"),
        };
        let reply = self.request_with(
            Method::Put,
            &self.named_path(key),
            bytes,
            false,
            &[precondition],
        )?;
        match reply.status {
            200 | 201 | 204 => Ok(true),
            409 | 412 => Ok(false),
            status => Err(miette!("PUT {key} failed: HTTP {status}")),
        }
    }

    /// HEAD on a key that cannot exist; Ok(status). Used by `login` to check
    /// the key works (404 means authenticated, 403 means rejected).
    pub fn probe(&self) -> Result<u16> {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let path = format!(
            "/{}/_probe/missing-{}-{nonce}",
            self.config.bucket,
            std::process::id()
        );
        Ok(self.request(Method::Head, &path, &[], false)?.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fake_id() -> String {
        "FAKEACCESSKEYID0000000000000000".to_owned()
    }

    fn fake_secret() -> String {
        "f".repeat(64)
    }

    fn env_of(pairs: &[(&str, &str)]) -> impl Fn(&str) -> Option<String> + use<> {
        let map: BTreeMap<String, String> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect();
        move |name| map.get(name).cloned()
    }

    fn file_of(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect()
    }

    #[test]
    fn missing_or_empty_endpoint_fails_closed() {
        for vars in [vec![], vec![("SILMARIL_CAS_ENDPOINT", " ")]] {
            let config = Config::from_vars(&env_of(&vars), &BTreeMap::new(), "f");
            let err = Client::new(config).err().unwrap().to_string();
            assert!(err.contains("set SILMARIL_CAS_ENDPOINT"), "{err}");
        }
    }

    #[test]
    fn defaults_with_explicit_endpoint() {
        let config = Config::from_vars(
            &env_of(&[("SILMARIL_CAS_ENDPOINT", "https://cas.example")]),
            &BTreeMap::new(),
            "credentials file x",
        );
        assert_eq!(config.endpoint, "https://cas.example");
        assert_eq!(config.bucket, DEFAULT_BUCKET);
        assert_eq!(config.region, "auto");
        assert!(config.creds.is_none());
        assert_eq!(config.creds_source, "none");
        let err = config.require_creds().unwrap_err().to_string();
        assert!(err.contains("trace-archive cas login"), "{err}");
    }

    #[test]
    fn environment_beats_file_beats_defaults() {
        let env = env_of(&[
            ("SILMARIL_CAS_BUCKET", "env-bucket"),
            ("SILMARIL_CAS_REGION", ""),
        ]);
        let file = file_of(&[
            ("SILMARIL_CAS_BUCKET", "file-bucket"),
            ("SILMARIL_CAS_ENDPOINT", "https://file.example/"),
            ("SILMARIL_CAS_REGION", "weur"),
        ]);
        let config = Config::from_vars(&env, &file, "credentials file /f");
        assert_eq!(config.bucket, "env-bucket");
        assert_eq!(config.endpoint, "https://file.example");
        // An empty environment value falls through to the file.
        assert_eq!(config.region, "weur");
    }

    #[test]
    fn combined_key_from_file_with_label() {
        let key = format!("{}:{}", fake_id(), fake_secret());
        let file = file_of(&[("SILMARIL_CAS_KEY", &key)]);
        let config = Config::from_vars(&env_of(&[]), &file, "credentials file /tmp/cas.env");
        let creds = config.require_creds().unwrap();
        assert_eq!(creds.access_key_id, fake_id());
        assert_eq!(creds.secret_access_key, fake_secret());
        assert_eq!(config.creds_source, "credentials file /tmp/cas.env");
    }

    #[test]
    fn combined_key_beats_split_pair_and_token() {
        let key = format!("{}:{}", fake_id(), fake_secret());
        let env = env_of(&[
            ("SILMARIL_CAS_KEY", &key),
            ("SILMARIL_CAS_ACCESS_KEY_ID", "OTHERID"),
            ("SILMARIL_CAS_SECRET_ACCESS_KEY", "othersecret"),
            ("SILMARIL_CAS_API_TOKEN", "faketoken"),
            ("SILMARIL_CAS_TOKEN_ID", "TOKID"),
        ]);
        let config = Config::from_vars(&env, &BTreeMap::new(), "credentials file x");
        assert_eq!(config.creds.unwrap().access_key_id, fake_id());
        assert_eq!(config.creds_source, "environment");
    }

    #[test]
    fn split_pair_and_malformed_combined_key() {
        let env = env_of(&[
            ("SILMARIL_CAS_KEY", "no-colon-here"),
            ("SILMARIL_CAS_ACCESS_KEY_ID", "SPLITID"),
        ]);
        let file = file_of(&[("SILMARIL_CAS_SECRET_ACCESS_KEY", "splitsecret")]);
        let config = Config::from_vars(&env, &file, "credentials file x");
        let creds = config.creds.unwrap();
        assert_eq!(creds.access_key_id, "SPLITID");
        assert_eq!(creds.secret_access_key, "splitsecret");
        assert_eq!(config.creds_source, "environment");
        // An incomplete split pair gives nothing.
        let half = Config::from_vars(
            &env_of(&[("SILMARIL_CAS_ACCESS_KEY_ID", "X")]),
            &BTreeMap::new(),
            "f",
        );
        assert!(half.creds.is_none());
    }

    #[test]
    fn api_token_is_last_resort() {
        let token = format!("cfat_{}", "A".repeat(40));
        let env = env_of(&[
            ("SILMARIL_CAS_API_TOKEN", &token),
            ("SILMARIL_CAS_TOKEN_ID", "TOKID"),
        ]);
        let config = Config::from_vars(&env, &BTreeMap::new(), "f");
        let creds = config.creds.unwrap();
        assert_eq!(creds.access_key_id, "TOKID");
        assert_eq!(creds.secret_access_key, sha256_hex(token.as_bytes()));
    }

    #[test]
    fn credentials_path_precedence() {
        let os = |pairs: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                pairs
                    .iter()
                    .find(|(k, _)| *k == name)
                    .map(|(_, v)| OsString::from(*v))
            }
        };
        assert_eq!(
            credentials_path_from(&os(&[
                ("SILMARIL_CAS_CREDENTIALS", "/x/creds.env"),
                ("XDG_CONFIG_HOME", "/xdg"),
                ("HOME", "/home/u"),
            ])),
            Some(PathBuf::from("/x/creds.env"))
        );
        assert_eq!(
            credentials_path_from(&os(&[("XDG_CONFIG_HOME", "/xdg"), ("HOME", "/home/u")])),
            Some(PathBuf::from("/xdg/silmaril/cas.env"))
        );
        assert_eq!(
            credentials_path_from(&os(&[("HOME", "/home/u")])),
            Some(PathBuf::from("/home/u/.config/silmaril/cas.env"))
        );
        assert_eq!(credentials_path_from(&os(&[])), None);
    }

    #[test]
    fn url_building() {
        let config = Config::from_vars(
            &env_of(&[
                ("SILMARIL_CAS_ENDPOINT", "https://e.example:8443/"),
                ("SILMARIL_CAS_BUCKET", "b"),
            ]),
            &BTreeMap::new(),
            "f",
        );
        let cid = Cid::of(b"hello");
        let url = config.url(&cid);
        let key = cid.object_key();
        assert_eq!(url, format!("https://e.example:8443/b/{key}"));
        assert!(
            url.contains("/b/blake3/") && url.ends_with("/bytes"),
            "{url}"
        );
        assert_eq!(
            config.split_endpoint().unwrap(),
            ("https://e.example:8443", "e.example:8443", "")
        );
        let default = Config::from_vars(
            &env_of(&[("SILMARIL_CAS_ENDPOINT", "https://cas.example")]),
            &BTreeMap::new(),
            "f",
        );
        assert_eq!(
            default.url(&cid),
            format!("https://cas.example/cas-v1/{key}")
        );
        assert_eq!(default.object_path(&cid), format!("/cas-v1/{key}"));
        let prefixed = Config {
            endpoint: "http://localhost:9000/s3".into(),
            ..default.clone()
        };
        assert_eq!(
            prefixed.split_endpoint().unwrap(),
            ("http://localhost:9000", "localhost:9000", "/s3")
        );
        let bad = Config {
            endpoint: "ftp://x".into(),
            ..default
        };
        assert!(bad.host().is_err());
    }

    #[test]
    fn client_requires_credentials() {
        let config = Config::from_vars(
            &env_of(&[("SILMARIL_CAS_ENDPOINT", "https://cas.example")]),
            &BTreeMap::new(),
            "f",
        );
        assert!(Client::new(config).is_err());
        let key = format!("{}:{}", fake_id(), fake_secret());
        let config = Config::from_vars(
            &env_of(&[
                ("SILMARIL_CAS_ENDPOINT", "https://cas.example"),
                ("SILMARIL_CAS_KEY", &key),
            ]),
            &BTreeMap::new(),
            "f",
        );
        assert!(Client::new(config).is_ok());
    }

    #[test]
    fn signed_headers_shape() {
        let key = format!("{}:{}", fake_id(), fake_secret());
        let config = Config::from_vars(
            &env_of(&[
                ("SILMARIL_CAS_ENDPOINT", "https://cas.example"),
                ("SILMARIL_CAS_KEY", &key),
            ]),
            &BTreeMap::new(),
            "f",
        );
        let client = Client::new(config).unwrap();
        let headers = client
            .signed_headers(Method::Head, "/cas-v1/blake3/x/bytes", EMPTY_SHA256)
            .unwrap();
        let names: Vec<_> = headers.iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(
            names,
            ["authorization", "x-amz-content-sha256", "x-amz-date"]
        );
        let auth = &headers[0].1;
        assert!(
            auth.starts_with("AWS4-HMAC-SHA256 Credential=FAKEACCESSKEYID"),
            "{auth}"
        );
        assert!(auth.contains("/auto/s3/aws4_request"), "{auth}");
        assert!(
            auth.contains("SignedHeaders=host;x-amz-content-sha256;x-amz-date"),
            "{auth}"
        );
        assert!(!auth.contains(&fake_secret()));
        assert_eq!(headers[2].1.len(), 16);
        // Debug output of the client's credentials never shows the secret.
        assert!(!format!("{:?}", client.creds).contains(&fake_secret()));
    }

    #[test]
    fn retry_policy() {
        assert!(transient_status(500));
        assert!(transient_status(503));
        assert!(transient_status(429));
        assert!(!transient_status(404));
        assert!(!transient_status(403));
        assert!(!transient_status(200));
        assert!(transient_error(&ureq::Error::ConnectionFailed));
        assert!(!transient_error(&ureq::Error::BadUri("x".into())));
        assert_eq!(backoff(1), Duration::from_millis(500));
        assert_eq!(backoff(2), Duration::from_millis(1000));
        assert_eq!(backoff(3), Duration::from_millis(2000));
    }

    #[test]
    fn empty_sha256_constant() {
        assert_eq!(sha256_hex(b""), EMPTY_SHA256);
    }

    #[test]
    fn env_file_parsing() {
        let vars = parse_env_file("# c\nexport A=\"x\"\nB = y\n\nC='z:w'\nnot a var\n");
        assert_eq!(vars["A"], "x");
        assert_eq!(vars["B"], "y");
        assert_eq!(vars["C"], "z:w");
        assert_eq!(vars.len(), 3);
    }
}

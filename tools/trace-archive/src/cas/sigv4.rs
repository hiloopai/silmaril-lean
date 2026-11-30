//! AWS Signature Version 4 for R2's S3 API (region `auto`, service `s3`),
//! signing headers only (`Authorization`, `x-amz-date`,
//! `x-amz-content-sha256`). Payload hashes are always computed
//! (no `UNSIGNED-PAYLOAD`).

use hmac::{Hmac, KeyInit, Mac};
use sha2::{Digest, Sha256};

type HmacSha256 = Hmac<Sha256>;

const ALGORITHM: &str = "AWS4-HMAC-SHA256";

/// Credentials: the R2 access key id and secret access key.
#[derive(Clone, PartialEq, Eq)]
pub struct Credentials {
    pub access_key_id: String,
    pub secret_access_key: String,
}

impl std::fmt::Debug for Credentials {
    /// Never prints the secret.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Credentials")
            .field("access_key_id", &self.access_key_id)
            .field("secret_access_key", &"<redacted>")
            .finish()
    }
}

/// A request to sign. `path` is the already URI-encoded absolute path
/// (e.g. `/cas-v1/blake3/<digest>/bytes`); `query` is the raw query string without `?`
/// (may be empty, and is canonicalised: params sorted, each name and value
/// URI-encoded per SigV4). `headers` are extra headers to sign (name, value);
/// `host` is always signed.
pub struct Request<'a> {
    pub method: &'a str,
    pub host: &'a str,
    pub path: &'a str,
    pub query: &'a str,
    pub headers: &'a [(&'a str, &'a str)],
    pub payload_sha256_hex: &'a str,
}

/// `YYYYMMDDTHHMMSSZ` for a Unix time in seconds (UTC), with no date crate.
pub fn amz_date(unix_seconds: u64) -> String {
    let days = unix_seconds / 86_400;
    let secs = unix_seconds % 86_400;
    let (year, month, day) = civil_from_days(days);
    format!(
        "{year:04}{month:02}{day:02}T{:02}{:02}{:02}Z",
        secs / 3600,
        (secs / 60) % 60,
        secs % 60
    )
}

/// The canonical request string (exposed for testing against the vectors).
pub fn canonical_request(
    req: &Request<'_>,
    amz_date: &str,
    include_content_sha_header: bool,
) -> String {
    let headers = canonical_headers(req, amz_date, include_content_sha_header);
    let mut out = String::new();
    out.push_str(req.method);
    out.push('\n');
    out.push_str(if req.path.is_empty() { "/" } else { req.path });
    out.push('\n');
    out.push_str(&canonical_query(req.query));
    out.push('\n');
    for (name, value) in &headers {
        out.push_str(name);
        out.push(':');
        out.push_str(value);
        out.push('\n');
    }
    out.push('\n');
    out.push_str(&signed_headers(&headers));
    out.push('\n');
    out.push_str(req.payload_sha256_hex);
    out
}

/// The `Authorization` header value. When `include_content_sha_header` is
/// true, `x-amz-date` and `x-amz-content-sha256` are signed headers (what R2
/// needs); when false, only `x-amz-date` is added (what the AWS test suite
/// vectors use).
pub fn authorization(
    creds: &Credentials,
    region: &str,
    service: &str,
    req: &Request<'_>,
    amz_date: &str,
    include_content_sha_header: bool,
) -> String {
    let headers = canonical_headers(req, amz_date, include_content_sha_header);
    let creq = canonical_request(req, amz_date, include_content_sha_header);
    let date = &amz_date[..amz_date.len().min(8)];
    let scope = format!("{date}/{region}/{service}/aws4_request");
    let sts = string_to_sign(amz_date, &scope, &creq);
    let key = signing_key(&creds.secret_access_key, date, region, service);
    let signature = data_encoding::HEXLOWER.encode(&hmac(&key, sts.as_bytes()));
    format!(
        "{ALGORITHM} Credential={}/{scope}, SignedHeaders={}, Signature={signature}",
        creds.access_key_id,
        signed_headers(&headers)
    )
}

/// The R2 S3 secret derived from a Cloudflare API token value: lowercase hex
/// SHA-256 of the token.
pub fn r2_secret_from_token(token: &str) -> String {
    data_encoding::HEXLOWER.encode(&Sha256::digest(token.as_bytes()))
}

/// SigV4 URI encoding of one path segment or query component (unreserved
/// characters `A-Za-z0-9-._~` kept, everything else `%XX` uppercase).
pub fn uri_encode(s: &str, encode_slash: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for &b in s.as_bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' => {
                out.push(b as char)
            }
            b'/' if !encode_slash => out.push('/'),
            _ => out.push_str(&format!("%{b:02X}")),
        }
    }
    out
}

/// `(year, month, day)` for a count of days since 1970-01-01 (Howard
/// Hinnant's `civil_from_days`, restricted to non-negative inputs).
fn civil_from_days(days: u64) -> (u64, u64, u64) {
    let z = days + 719_468;
    let era = z / 146_097;
    let doe = z % 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + u64::from(month <= 2);
    (year, month, day)
}

/// The signed headers as sorted `(lowercase name, normalised value)` pairs:
/// `host`, the extra headers, `x-amz-date` and optionally
/// `x-amz-content-sha256`. Extra headers that collide with one of the
/// automatic ones are ignored (the automatic value wins); repeated extra
/// headers are joined with `,` in order, as SigV4 specifies.
fn canonical_headers(
    req: &Request<'_>,
    amz_date: &str,
    include_content_sha_header: bool,
) -> Vec<(String, String)> {
    let mut auto = vec![
        ("host".to_owned(), normalise_value(req.host)),
        ("x-amz-date".to_owned(), amz_date.to_owned()),
    ];
    if include_content_sha_header {
        auto.push((
            "x-amz-content-sha256".to_owned(),
            req.payload_sha256_hex.to_owned(),
        ));
    }
    let mut merged: std::collections::BTreeMap<String, String> = auto.into_iter().collect();
    let auto_names: Vec<String> = merged.keys().cloned().collect();
    for (name, value) in req.headers {
        let name = name.trim().to_ascii_lowercase();
        if auto_names.contains(&name) {
            continue;
        }
        let value = normalise_value(value);
        merged
            .entry(name)
            .and_modify(|v| {
                v.push(',');
                v.push_str(&value);
            })
            .or_insert(value);
    }
    merged.into_iter().collect()
}

/// Trims a header value and collapses internal runs of spaces/tabs to one
/// space.
fn normalise_value(v: &str) -> String {
    v.split([' ', '\t'])
        .filter(|p| !p.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn signed_headers(headers: &[(String, String)]) -> String {
    headers
        .iter()
        .map(|(n, _)| n.as_str())
        .collect::<Vec<_>>()
        .join(";")
}

/// Canonical query string: `&`-separated parameters, each name and value
/// URI-encoded (slashes too), sorted by encoded name then value. A parameter
/// without `=` has an empty value.
fn canonical_query(query: &str) -> String {
    let mut params: Vec<(String, String)> = query
        .split('&')
        .filter(|p| !p.is_empty())
        .map(|p| {
            let (n, v) = p.split_once('=').unwrap_or((p, ""));
            (uri_encode(n, true), uri_encode(v, true))
        })
        .collect();
    params.sort();
    params
        .iter()
        .map(|(n, v)| format!("{n}={v}"))
        .collect::<Vec<_>>()
        .join("&")
}

fn string_to_sign(amz_date: &str, scope: &str, canonical_request: &str) -> String {
    let hash = data_encoding::HEXLOWER.encode(&Sha256::digest(canonical_request.as_bytes()));
    format!("{ALGORITHM}\n{amz_date}\n{scope}\n{hash}")
}

fn hmac(key: &[u8], data: &[u8]) -> Vec<u8> {
    let mut mac = HmacSha256::new_from_slice(key).expect("HMAC accepts keys of any length");
    mac.update(data);
    mac.finalize().into_bytes().to_vec()
}

fn signing_key(secret: &str, date: &str, region: &str, service: &str) -> Vec<u8> {
    let k_date = hmac(format!("AWS4{secret}").as_bytes(), date.as_bytes());
    let k_region = hmac(&k_date, region.as_bytes());
    let k_service = hmac(&k_region, service.as_bytes());
    hmac(&k_service, b"aws4_request")
}

#[cfg(test)]
mod tests {
    //! Canonical requests and strings to sign come from the AWS SigV4 test
    //! suite and the Amazon S3 GET Object signing example. Signatures use
    //! synthetic credentials and were computed independently with Python HMAC.
    use super::*;

    const EMPTY_SHA: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    const SUITE_DATE: &str = "20150830T123600Z";

    fn suite_creds() -> Credentials {
        Credentials {
            access_key_id: "I".repeat(20),
            secret_access_key: "s".repeat(40),
        }
    }

    fn suite_req<'a>(method: &'a str, query: &'a str) -> Request<'a> {
        Request {
            method,
            host: "example.amazonaws.com",
            path: "/",
            query,
            headers: &[],
            payload_sha256_hex: EMPTY_SHA,
        }
    }

    fn check_suite(req: &Request<'_>, creq: &str, sts: &str, authz: &str) {
        assert_eq!(canonical_request(req, SUITE_DATE, false), creq);
        let got_sts = string_to_sign(SUITE_DATE, "20150830/us-east-1/service/aws4_request", creq);
        assert_eq!(got_sts, sts);
        assert_eq!(
            authorization(
                &suite_creds(),
                "us-east-1",
                "service",
                req,
                SUITE_DATE,
                false
            ),
            authz
        );
    }

    #[test]
    fn suite_get_vanilla() {
        check_suite(
            &suite_req("GET", ""),
            "GET\n/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\n\
             e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "AWS4-HMAC-SHA256\n20150830T123600Z\n20150830/us-east-1/service/aws4_request\n\
             bb579772317eb040ac9ed261061d46c1f17a8133879d6129b6e1c25292927e63",
            &format!(
                "AWS4-HMAC-SHA256 Credential={}/20150830/us-east-1/service/aws4_request, \
             SignedHeaders=host;x-amz-date, \
             Signature=22e24adcdb0814ea83f77ada758de87416f0f60905759a2455b01654bb5e7445",
                "I".repeat(20)
            ),
        );
    }

    #[test]
    fn suite_get_vanilla_query_order_key_case() {
        check_suite(
            &suite_req("GET", "Param2=value2&Param1=value1"),
            "GET\n/\nParam1=value1&Param2=value2\nhost:example.amazonaws.com\n\
             x-amz-date:20150830T123600Z\n\nhost;x-amz-date\n\
             e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "AWS4-HMAC-SHA256\n20150830T123600Z\n20150830/us-east-1/service/aws4_request\n\
             816cd5b414d056048ba4f7c5386d6e0533120fb1fcfa93762cf0fc39e2cf19e0",
            &format!(
                "AWS4-HMAC-SHA256 Credential={}/20150830/us-east-1/service/aws4_request, \
             SignedHeaders=host;x-amz-date, \
             Signature=bff5e54e81f5f7c5466c3e328432f4efd18bd92563d16ba7e187cb289589742d",
                "I".repeat(20)
            ),
        );
    }

    #[test]
    fn suite_post_vanilla() {
        check_suite(
            &suite_req("POST", ""),
            "POST\n/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\n\
             e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "AWS4-HMAC-SHA256\n20150830T123600Z\n20150830/us-east-1/service/aws4_request\n\
             553f88c9e4d10fc9e109e2aeb65f030801b70c2f6468faca261d401ae622fc87",
            &format!(
                "AWS4-HMAC-SHA256 Credential={}/20150830/us-east-1/service/aws4_request, \
             SignedHeaders=host;x-amz-date, \
             Signature=471cbcb278400115fd2759c8ad3285f43e967dbced0065695701e9be220daa41",
                "I".repeat(20)
            ),
        );
    }

    #[test]
    fn s3_get_object_example() {
        let creds = Credentials {
            access_key_id: "I".repeat(20),
            secret_access_key: "s".repeat(40),
        };
        let req = Request {
            method: "GET",
            host: "examplebucket.s3.amazonaws.com",
            path: "/test.txt",
            query: "",
            headers: &[("Range", "bytes=0-9")],
            payload_sha256_hex: EMPTY_SHA,
        };
        let date = "20130524T000000Z";
        let creq = canonical_request(&req, date, true);
        assert_eq!(
            creq,
            "GET\n/test.txt\n\nhost:examplebucket.s3.amazonaws.com\nrange:bytes=0-9\n\
             x-amz-content-sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\n\
             x-amz-date:20130524T000000Z\n\nhost;range;x-amz-content-sha256;x-amz-date\n\
             e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            string_to_sign(date, "20130524/us-east-1/s3/aws4_request", &creq),
            "AWS4-HMAC-SHA256\n20130524T000000Z\n20130524/us-east-1/s3/aws4_request\n\
             7344ae5b7ee6c3e7e6b0fe0640412a37625d1fbfff95c48bbb2dc43964946972"
        );
        assert_eq!(
            authorization(&creds, "us-east-1", "s3", &req, date, true),
            format!(
                "AWS4-HMAC-SHA256 Credential={}/20130524/us-east-1/s3/aws4_request, \
             SignedHeaders=host;range;x-amz-content-sha256;x-amz-date, \
             Signature=bdbf154eb2371c190f1916009b6586e3746c3ecb14fe0dd4c409a4c33d05c8d4",
                "I".repeat(20)
            )
        );
    }

    #[test]
    fn extra_headers_cannot_override_automatic_ones() {
        let base = suite_req("GET", "");
        let with_dupes = Request {
            headers: &[("Host", "evil.example"), ("X-Amz-Date", "19990101T000000Z")],
            ..suite_req("GET", "")
        };
        assert_eq!(
            canonical_request(&with_dupes, SUITE_DATE, false),
            canonical_request(&base, SUITE_DATE, false)
        );
    }

    #[test]
    fn header_values_are_trimmed_and_collapsed_and_repeats_joined() {
        let req = Request {
            headers: &[("My-Header", "  a   b \t c "), ("my-header", "d")],
            ..suite_req("GET", "")
        };
        let creq = canonical_request(&req, SUITE_DATE, false);
        assert!(creq.contains("\nmy-header:a b c,d\n"), "{creq}");
        assert!(creq.contains("\nhost;my-header;x-amz-date\n"), "{creq}");
    }

    #[test]
    fn query_is_encoded_and_sorted() {
        assert_eq!(canonical_query(""), "");
        assert_eq!(canonical_query("b=2&a=1&a=0"), "a=0&a=1&b=2");
        assert_eq!(canonical_query("acl"), "acl=");
        assert_eq!(canonical_query("prefix=a/b c"), "prefix=a%2Fb%20c");
    }

    #[test]
    fn empty_path_canonicalises_to_slash() {
        let req = Request {
            path: "",
            ..suite_req("GET", "")
        };
        assert!(canonical_request(&req, SUITE_DATE, false).starts_with("GET\n/\n"));
    }

    #[test]
    fn amz_date_known_dates() {
        assert_eq!(amz_date(0), "19700101T000000Z");
        assert_eq!(amz_date(1_440_938_160), "20150830T123600Z");
        assert_eq!(amz_date(951_782_400), "20000229T000000Z");
        assert_eq!(amz_date(1_709_251_199), "20240229T235959Z");
        assert_eq!(amz_date(1_790_812_800), "20261001T000000Z");
        assert_eq!(amz_date(4_107_542_400), "21000301T000000Z");
    }

    #[test]
    fn uri_encode_cases() {
        assert_eq!(uri_encode("AZaz09-._~", true), "AZaz09-._~");
        assert_eq!(uri_encode("a/b", false), "a/b");
        assert_eq!(uri_encode("a/b", true), "a%2Fb");
        assert_eq!(uri_encode("a b+c=d&e", true), "a%20b%2Bc%3Dd%26e");
        assert_eq!(uri_encode("%", true), "%25");
        assert_eq!(uri_encode("\u{e9}", true), "%C3%A9");
        assert_eq!(uri_encode("", true), "");
    }

    #[test]
    fn r2_secret_is_sha256_hex() {
        assert_eq!(
            r2_secret_from_token("abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(r2_secret_from_token(""), EMPTY_SHA);
    }

    #[test]
    fn debug_hides_secret() {
        let fake = format!("sk-ant-oat01-{}", "A".repeat(40));
        let creds = Credentials {
            access_key_id: "I".repeat(20),
            secret_access_key: fake.clone(),
        };
        let shown = format!("{creds:?} {creds:#?}");
        assert!(!shown.contains(&fake));
        assert!(!shown.contains("AAAAAAAAAA"));
        assert!(shown.contains(&creds.access_key_id));
    }
}

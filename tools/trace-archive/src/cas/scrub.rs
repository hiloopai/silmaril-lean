//! Secret scrubbing before upload.
//!
//! Pattern detectors (kind in parentheses):
//! - `sk-ant-oat\d\d-[A-Za-z0-9_-]+` (`claude-oauth`)
//! - `sk-ant-api\d\d-[A-Za-z0-9_-]+` (`anthropic-api-key`)
//! - `cfat_[A-Za-z0-9]+` (`cloudflare-token`)
//! - `sk-or-v1-[0-9a-f]+` (`openrouter-key`)
//! - `gh[pousr]_[A-Za-z0-9]{20,}` and `github_pat_[A-Za-z0-9_]{20,}` (`github-token`)
//! - `AKIA[0-9A-Z]{16}` (`aws-access-key-id`)
//! - `-----BEGIN [A-Z ]*PRIVATE KEY-----` … `-----END [A-Z ]*PRIVATE KEY-----`
//!   (`private-key`; the whole block, also when its newlines are JSON-escaped
//!   as `\n`)
//!
//! Exact values: known secrets read from local credential files, with the
//! kind given by the caller (e.g. `r2-access-key-id`, `r2-secret`). Every
//! occurrence of a known value is replaced. Truncated pastes are caught as
//! well: any substring of the text that equals a prefix (length ≥ 16) of a
//! known value, and is not followed by a further `[A-Za-z0-9]` character
//! that would extend it, is replaced too, the longest match winning.
//! A matched prefix counts as the same unique value as the full secret.
//! Encoded spellings of a known value are replaced the same way, as the same
//! unique value: JSON-escaped (once or twice, `/` optionally as `\/`),
//! percent-encoded, and base64 (standard or URL-safe, at any alignment
//! inside a longer encoded buffer; the at most two boundary characters that
//! mix in neighbouring bytes are left).
//!
//! Pattern matches are searched overlapping, so a token that starts inside
//! another match and runs past it is redacted in full.
//!
//! Replacement: `[REDACTED:<kind>#<n>]`, where `n` counts distinct values per
//! kind within one input, from 1, in order of first appearance. Pattern
//! matches that are also known values take the known value's kind.
//! Known values shorter than 16 characters are ignored.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};

use regex::bytes::Regex;
use sha2::{Digest, Sha256};

/// Shortest known value (and shortest matched prefix of one), in bytes.
const MIN_KNOWN: usize = 16;

/// All pattern detectors as one alternation, so the input is scanned once.
/// The private-key block comes first; its body is restricted to PEM
/// characters (base64, whitespace, `\` and `n` for JSON-escaped newlines,
/// and the `Proc-Type`/`DEK-Info` header punctuation), so it cannot run
/// across unrelated JSON. A `BEGIN` line with no matching `END` (a truncated
/// paste) is still redacted up to the end of its PEM-looking body.
const PATTERNS: &str = concat!(
    r"(?-u)",
    r"-----BEGIN [A-Z ]*PRIVATE KEY-----[A-Za-z0-9+/=\s\\:,.\-]*?-----END [A-Z ]*PRIVATE KEY-----",
    r"|-----BEGIN [A-Z ]*PRIVATE KEY-----[A-Za-z0-9+/=\s\\:,.]*",
    r"|sk-ant-oat[0-9]{2}-[A-Za-z0-9_\-]+",
    r"|sk-ant-api[0-9]{2}-[A-Za-z0-9_\-]+",
    r"|cfat_[A-Za-z0-9]+",
    r"|sk-or-v1-[0-9a-f]+",
    r"|gh[pousr]_[A-Za-z0-9]{20,}",
    r"|github_pat_[A-Za-z0-9_]{20,}",
    r"|AKIA[0-9A-Z]{16}",
);

/// The kind of a pattern match, from its leading bytes.
fn pattern_kind(m: &[u8]) -> &'static str {
    if m.starts_with(b"-----BEGIN") {
        "private-key"
    } else if m.starts_with(b"sk-ant-oat") {
        "claude-oauth"
    } else if m.starts_with(b"sk-ant-api") {
        "anthropic-api-key"
    } else if m.starts_with(b"cfat_") {
        "cloudflare-token"
    } else if m.starts_with(b"sk-or-v1-") {
        "openrouter-key"
    } else if m.starts_with(b"AKIA") {
        "aws-access-key-id"
    } else {
        // `gh[pousr]_` and `github_pat_`
        "github-token"
    }
}

/// One known secret value and its kind.
#[derive(Clone)]
pub struct Known {
    pub kind: String,
    pub value: String,
}

/// The scrubber: compiled detectors plus the known values.
pub struct Scrubber {
    patterns: Regex,
    /// Known values of at least [`MIN_KNOWN`] bytes, deduplicated by value
    /// (the first kind given wins).
    known: Vec<Known>,
    /// Every searched spelling of a known value (itself, plus its JSON-,
    /// URL- and base64-encoded forms; see [`encodings`]) → index into `known`.
    known_by_value: HashMap<Vec<u8>, usize>,
    /// The searched spellings: (bytes, index into `known`).
    spellings: Vec<(Vec<u8>, usize)>,
    /// Alternation of the distinct [`MIN_KNOWN`]-byte prefixes of the
    /// spellings; `None` when there are none.
    prefixes: Option<Regex>,
    /// Prefix → indices into `spellings` sharing it.
    by_prefix: HashMap<Vec<u8>, Vec<usize>>,
}

/// JSON string escaping of `value` (without the quotes).
fn json_escape(value: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(value.len());
    for &b in value {
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\t' => out.extend_from_slice(b"\\t"),
            0..0x20 => out.extend_from_slice(format!("\\u{b:04x}").as_bytes()),
            _ => out.push(b),
        }
    }
    out
}

/// Percent-encoding of every byte outside `A-Za-z0-9-._~`.
fn url_escape(value: &[u8], upper: bool) -> Vec<u8> {
    let mut out = Vec::with_capacity(value.len());
    for &b in value {
        if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
            out.push(b);
        } else if upper {
            out.extend_from_slice(format!("%{b:02X}").as_bytes());
        } else {
            out.extend_from_slice(format!("%{b:02x}").as_bytes());
        }
    }
    out
}

/// The base64 characters that depend only on `value`'s bytes when `value`
/// sits at byte offset `k` (mod 3) inside a longer encoded buffer: the
/// stable middle of its encoding, whatever surrounds it.
fn base64_core(value: &[u8], k: usize, enc: &data_encoding::Encoding) -> Vec<u8> {
    let mut padded = vec![0u8; k];
    padded.extend_from_slice(value);
    let text = enc.encode(&padded);
    let (lo, hi) = (8 * k, 8 * (k + value.len()));
    // Character j covers bits [6j, 6j + 6).
    let first = lo.div_ceil(6);
    let last = hi / 6; // exclusive
    text.as_bytes()
        .get(first..last.max(first))
        .unwrap_or_default()
        .to_vec()
}

/// The spellings of a known value searched for besides the value itself:
/// JSON-escaped (once and twice, as in a JSON string inside a JSON string,
/// and with `/` escaped as `\/`), percent-encoded (upper- and lower-case
/// hex), and base64 (standard and URL-safe alphabets, at each of the three
/// byte alignments). Shorter than [`MIN_KNOWN`] spellings are dropped.
fn encodings(value: &[u8]) -> Vec<Vec<u8>> {
    let once = json_escape(value);
    let twice = json_escape(&once);
    let slashed: Vec<u8> = once
        .iter()
        .flat_map(|&b| if b == b'/' { b"\\/".to_vec() } else { vec![b] })
        .collect();
    let mut out = vec![
        once,
        twice,
        slashed,
        url_escape(value, true),
        url_escape(value, false),
    ];
    for enc in [&data_encoding::BASE64, &data_encoding::BASE64URL] {
        for k in 0..3 {
            out.push(base64_core(value, k, enc));
        }
    }
    out.retain(|v| v.len() >= MIN_KNOWN && v.as_slice() != value);
    out
}

/// What scrubbing found in one input.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Report {
    /// Number of replaced occurrences.
    pub instances: usize,
    /// Distinct secret values (per kind) that were replaced.
    pub unique: usize,
    /// kind → (instances, unique).
    pub by_kind: BTreeMap<String, (usize, usize)>,
}

impl Report {
    /// e.g. `7 instances, 3 unique (claude-oauth:2, cloudflare-token:1)`,
    /// with unique counts per kind in the parentheses, kinds sorted.
    pub fn summary(&self) -> String {
        let mut s = format!("{} instances, {} unique", self.instances, self.unique);
        if !self.by_kind.is_empty() {
            let parts: Vec<String> = self
                .by_kind
                .iter()
                .map(|(kind, (_, unique))| format!("{kind}:{unique}"))
                .collect();
            s.push_str(&format!(" ({})", parts.join(", ")));
        }
        s
    }

    /// Kinds as a comma-separated list, sorted (for the catalogue).
    pub fn kinds(&self) -> String {
        self.by_kind.keys().cloned().collect::<Vec<_>>().join(",")
    }
}

/// What a match stands for, for numbering: a known value, or the matched
/// bytes of a pattern hit.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Ident {
    Known(usize),
    Raw(usize, usize),
}

#[derive(Clone, Copy)]
struct Candidate {
    start: usize,
    end: usize,
    ident: Ident,
    /// Pattern kind (unused for known values).
    kind: &'static str,
    /// The whole known value matched, not just a prefix of it.
    exact: bool,
}

impl Candidate {
    /// Longest wins; on a tie a known value beats a pattern, and an exact
    /// value beats a prefix.
    fn rank(&self) -> (usize, bool, bool) {
        (
            self.end - self.start,
            matches!(self.ident, Ident::Known(_)),
            self.exact,
        )
    }
}

/// A redacted span: the union of overlapping candidates, represented by the
/// best-ranked one.
struct Region {
    start: usize,
    end: usize,
    best: Candidate,
}

/// The default value-shape for `<id>:<secret>` combined keys.
fn split_combined(value: &str) -> Option<(&str, &str)> {
    let (id, secret) = value.split_once(':')?;
    let ok = |s: &str| !s.is_empty() && !s.contains(':') && !s.chars().any(char::is_whitespace);
    (ok(id) && ok(secret) && !secret.starts_with("//")).then_some((id, secret))
}

/// Parses `KEY=VALUE` lines like `crate::cas::store::parse_env_file`.
fn parse_env(text: &str) -> Vec<(String, String)> {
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

/// The known values one env variable contributes.
fn classify_env(name: &str, value: &str) -> Vec<Known> {
    let known = |kind: &str, value: &str| Known {
        kind: kind.to_owned(),
        value: value.to_owned(),
    };
    if value.is_empty()
        || ["ACCOUNT_ID", "ENDPOINT", "BUCKET", "PREFIX", "REGION"]
            .iter()
            .any(|suffix| name.ends_with(suffix))
    {
        return Vec::new();
    }
    if let Some((id, secret)) = split_combined(value) {
        return vec![known("r2-access-key-id", id), known("r2-secret", secret)];
    }
    if name.ends_with("ACCESS_KEY_ID") {
        return vec![known("r2-access-key-id", value)];
    }
    if name.ends_with("SECRET_ACCESS_KEY") {
        return vec![known("r2-secret", value)];
    }
    if name.contains("API_TOKEN") {
        let derived = data_encoding::HEXLOWER.encode(&Sha256::digest(value.as_bytes()));
        return vec![
            known("cloudflare-token", value),
            known("r2-secret", &derived),
        ];
    }
    if name == "CLAUDE_CODE_OAUTH_TOKEN" {
        return vec![known("claude-oauth", value)];
    }
    if value.len() >= MIN_KNOWN {
        return vec![known("secret", value)];
    }
    Vec::new()
}

fn is_alnum(b: u8) -> bool {
    b.is_ascii_alphanumeric()
}

impl Scrubber {
    pub fn new(known: Vec<Known>) -> Self {
        let patterns = Regex::new(PATTERNS).expect("scrub patterns compile");
        let mut kept: Vec<Known> = Vec::new();
        let mut known_by_value = HashMap::new();
        let mut spellings: Vec<(Vec<u8>, usize)> = Vec::new();
        for k in known {
            if k.value.len() < MIN_KNOWN || known_by_value.contains_key(k.value.as_bytes()) {
                continue;
            }
            known_by_value.insert(k.value.as_bytes().to_vec(), kept.len());
            spellings.push((k.value.as_bytes().to_vec(), kept.len()));
            kept.push(k);
        }
        // Encoded spellings come after every plain value, so a plain value
        // never loses its own kind to another value's encoding.
        for (i, k) in kept.iter().enumerate() {
            for spelling in encodings(k.value.as_bytes()) {
                if !known_by_value.contains_key(&spelling) {
                    known_by_value.insert(spelling.clone(), i);
                    spellings.push((spelling, i));
                }
            }
        }
        let mut by_prefix: HashMap<Vec<u8>, Vec<usize>> = HashMap::new();
        for (i, (spelling, _)) in spellings.iter().enumerate() {
            by_prefix
                .entry(spelling[..MIN_KNOWN].to_vec())
                .or_default()
                .push(i);
        }
        let prefixes = (!by_prefix.is_empty()).then(|| {
            let mut alts: Vec<String> = by_prefix
                .keys()
                .map(|p| p.iter().map(|b| format!("\\x{b:02x}")).collect())
                .collect();
            alts.sort();
            Regex::new(&format!("(?-u)(?:{})", alts.join("|"))).expect("known prefixes compile")
        });
        Self {
            patterns,
            known: kept,
            known_by_value,
            spellings,
            prefixes,
            by_prefix,
        }
    }

    /// Reads known values from `KEY=VALUE` env files (see
    /// `crate::cas::store::parse_env_file`-style parsing: `export ` prefix, quotes,
    /// `#` comments). Kinds by variable name:
    /// - a value of the form `<id>:<secret>` (e.g. `SILMARIL_*_KEY`) is split
    ///   and both halves added: `r2-access-key-id` and `r2-secret`;
    /// - names ending in `ACCESS_KEY_ID` → `r2-access-key-id`;
    /// - names ending in `SECRET_ACCESS_KEY` → `r2-secret`;
    /// - names containing `API_TOKEN` → `cloudflare-token`, and the derived
    ///   R2 secret (SHA-256 hex of the token) is also added as `r2-secret`;
    /// - `CLAUDE_CODE_OAUTH_TOKEN` → `claude-oauth`;
    /// - names ending in `ACCOUNT_ID`, `ENDPOINT`, `BUCKET`, `PREFIX`,
    ///   `REGION` are not secrets and skipped;
    /// - anything else with a value of 16+ characters → `secret`.
    ///
    /// Optional files that cannot be read are skipped silently.
    #[cfg(test)]
    fn known_from_env_files(paths: &[&Path]) -> Vec<Known> {
        paths
            .iter()
            .filter_map(|path| Self::read_env_file(path).ok())
            .flatten()
            .collect()
    }

    pub(super) fn read_env_file(path: &Path) -> io::Result<Vec<Known>> {
        let text = std::fs::read_to_string(path)?;
        Ok(parse_env(&text)
            .into_iter()
            .flat_map(|(name, value)| classify_env(&name, &value))
            .collect())
    }

    /// Known values from `(name, value)` pairs (e.g. environment variables),
    /// classified by name exactly as in the policy files.
    pub fn known_from_vars<'a>(vars: impl IntoIterator<Item = (&'a str, &'a str)>) -> Vec<Known> {
        vars.into_iter()
            .flat_map(|(name, value)| classify_env(name, value.trim()))
            .collect()
    }

    /// The default credential files:`~/.config/silmaril/{cache,cas,r2}.env`
    /// and `~/.config/claude/token.env` (honouring `XDG_CONFIG_HOME`).
    pub fn default_secret_files() -> Vec<std::path::PathBuf> {
        let config = std::env::var_os("XDG_CONFIG_HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".config")));
        let Some(config) = config else {
            return Vec::new();
        };
        [
            "silmaril/cache.env",
            "silmaril/cas.env",
            "silmaril/r2.env",
            "claude/token.env",
        ]
        .iter()
        .map(|rel| config.join(rel))
        .collect()
    }

    /// Finds and reports secrets without changing anything.
    pub fn scan(&self, input: &[u8]) -> Report {
        self.run(input, None)
    }

    /// Replaces every secret. Input need not be UTF-8; work on bytes.
    pub fn scrub(&self, input: &[u8]) -> (Vec<u8>, Report) {
        let mut out = Vec::with_capacity(input.len());
        let report = self.run(input, Some(&mut out));
        (out, report)
    }

    /// The best known-value candidate starting at `start`, where the input
    /// there begins with a known prefix.
    fn known_at(&self, input: &[u8], start: usize) -> Option<Candidate> {
        let rest = &input[start..];
        let ids = self.by_prefix.get(&rest[..MIN_KNOWN])?;
        let mut best: Option<Candidate> = None;
        for &s in ids {
            let (value, i) = (&self.spellings[s].0, self.spellings[s].1);
            let common = value.iter().zip(rest).take_while(|(a, b)| a == b).count();
            let (len, exact) = if common == value.len() {
                (common, true)
            } else {
                // A prefix counts only where the text does not go on with an
                // alphanumeric character that would extend it.
                match (MIN_KNOWN..=common)
                    .rev()
                    .find(|&l| rest.get(l).is_none_or(|&b| !is_alnum(b)))
                {
                    Some(l) => (l, false),
                    None => continue,
                }
            };
            let cand = Candidate {
                start,
                end: start + len,
                ident: Ident::Known(i),
                kind: "",
                exact,
            };
            if best.is_none_or(|b| cand.rank() > b.rank()) {
                best = Some(cand);
            }
        }
        best
    }

    /// All candidates, sorted by start.
    fn candidates(&self, input: &[u8]) -> Vec<Candidate> {
        let mut cands = Vec::new();
        // Overlapping search, as for known prefixes below: a token that
        // starts inside another match and runs past its end (`cfat_xghp_…`
        // matches `cfat_xghp`, then `ghp_…` starts inside it) is still seen.
        let mut pos = 0;
        while let Some(m) = self.patterns.find_at(input, pos) {
            pos = m.start() + 1;
            let ident = match self.known_by_value.get(m.as_bytes()) {
                Some(&i) => Ident::Known(i),
                None => Ident::Raw(m.start(), m.end()),
            };
            cands.push(Candidate {
                start: m.start(),
                end: m.end(),
                ident,
                kind: pattern_kind(m.as_bytes()),
                exact: matches!(ident, Ident::Known(_)),
            });
        }
        if let Some(prefixes) = &self.prefixes {
            // Overlapping search: resume one byte after each hit's start, so a
            // known value starting inside another's prefix is still seen.
            let mut pos = 0;
            while let Some(m) = prefixes.find_at(input, pos) {
                if let Some(c) = self.known_at(input, m.start()) {
                    cands.push(c);
                }
                pos = m.start() + 1;
            }
        }
        cands.sort_by_key(|c| c.start);
        cands
    }

    /// Merges overlapping candidates into regions.
    fn regions(&self, input: &[u8]) -> Vec<Region> {
        let mut regions: Vec<Region> = Vec::new();
        for c in self.candidates(input) {
            match regions.last_mut() {
                Some(r) if c.start < r.end => {
                    r.end = r.end.max(c.end);
                    if c.rank() > r.best.rank() {
                        r.best = c;
                    }
                }
                _ => regions.push(Region {
                    start: c.start,
                    end: c.end,
                    best: c,
                }),
            }
        }
        regions
    }

    fn run(&self, input: &[u8], mut out: Option<&mut Vec<u8>>) -> Report {
        enum Key<'a> {
            Known(usize),
            Raw(&'a [u8]),
        }
        let mut report = Report::default();
        // (kind, value) → number; numbers per kind come from by_kind's unique.
        let mut numbers: HashMap<(&str, Vec<u8>), usize> = HashMap::new();
        let mut known_numbers: HashMap<usize, usize> = HashMap::new();
        let mut copied = 0;
        for r in self.regions(input) {
            let (kind, key) = match r.best.ident {
                Ident::Known(i) => (self.known[i].kind.as_str(), Key::Known(i)),
                Ident::Raw(s, e) => (r.best.kind, Key::Raw(&input[s..e])),
            };
            let entry = report.by_kind.entry(kind.to_owned()).or_default();
            entry.0 += 1;
            report.instances += 1;
            let existing = match &key {
                Key::Known(i) => known_numbers.get(i).copied(),
                Key::Raw(bytes) => numbers.get(&(kind, bytes.to_vec())).copied(),
            };
            let n = existing.unwrap_or_else(|| {
                entry.1 += 1;
                report.unique += 1;
                let n = entry.1;
                match &key {
                    Key::Known(i) => {
                        known_numbers.insert(*i, n);
                    }
                    Key::Raw(bytes) => {
                        numbers.insert((kind, bytes.to_vec()), n);
                    }
                }
                n
            });
            if let Some(out) = out.as_deref_mut() {
                out.extend_from_slice(&input[copied..r.start]);
                out.extend_from_slice(format!("[REDACTED:{kind}#{n}]").as_bytes());
                copied = r.end;
            }
        }
        if let Some(out) = out {
            out.extend_from_slice(&input[copied..]);
        }
        report
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn rep(n: usize, c: char) -> String {
        std::iter::repeat_n(c, n).collect()
    }

    /// An obviously fake 64-hex "secret" (not periodic, so copies of it
    /// placed side by side do not overlap).
    fn fake_hex() -> String {
        (1..=4u8).map(|i| format!("{i:016x}")).collect()
    }

    fn known(kind: &str, value: &str) -> Known {
        Known {
            kind: kind.to_owned(),
            value: value.to_owned(),
        }
    }

    fn scrub_str(s: &Scrubber, input: &str) -> (String, Report) {
        let (out, report) = s.scrub(input.as_bytes());
        assert_eq!(s.scan(input.as_bytes()), report, "scan agrees with scrub");
        (String::from_utf8(out).unwrap(), report)
    }

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "sil-scrub-test-{tag}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn detects_each_pattern() {
        let s = Scrubber::new(Vec::new());
        let cases = [
            (format!("sk-ant-oat01-{}", rep(40, 'A')), "claude-oauth"),
            (
                format!("sk-ant-api03-{}_-x", rep(40, 'A')),
                "anthropic-api-key",
            ),
            (format!("cfat_{}", rep(40, 'A')), "cloudflare-token"),
            (format!("sk-or-v1-{}", rep(64, 'a')), "openrouter-key"),
            (format!("ghp_{}", rep(36, 'A')), "github-token"),
            (format!("gho_{}", rep(20, 'A')), "github-token"),
            (format!("ghs_{}", rep(30, 'B')), "github-token"),
            (
                format!("github_pat_{}", rep(22, 'A') + "_" + &rep(20, 'B')),
                "github-token",
            ),
            (format!("AKIA{}", rep(16, 'A')), "aws-access-key-id"),
        ];
        for (secret, kind) in cases {
            let input = format!("{{\"text\":\"token {secret} here\"}}");
            let (out, report) = scrub_str(&s, &input);
            assert_eq!(
                out,
                format!("{{\"text\":\"token [REDACTED:{kind}#1] here\"}}")
            );
            assert_eq!(report.instances, 1);
            assert_eq!(report.by_kind.get(kind), Some(&(1, 1)));
        }
    }

    #[test]
    fn pattern_near_misses_are_left_alone() {
        let s = Scrubber::new(Vec::new());
        for input in [
            "sk-ant-oat1-AAAA".to_owned(),
            format!("ghp_{}", rep(19, 'A')),
            format!("AKIA{}", rep(15, 'A')),
            "sk-or-v1-".to_owned(),
            "cfat_".to_owned(),
            format!("github_pat_{}", rep(19, 'A')),
        ] {
            let (out, report) = scrub_str(&s, &input);
            assert_eq!(out, input);
            assert_eq!(report, Report::default());
        }
    }

    #[test]
    fn aws_key_matches_exactly_twenty() {
        let s = Scrubber::new(Vec::new());
        let (out, _) = scrub_str(&s, &format!("AKIA{}xyz", rep(16, 'A')));
        assert_eq!(out, "[REDACTED:aws-access-key-id#1]xyz");
    }

    #[test]
    fn exact_known_values() {
        let secret = fake_hex();
        let s = Scrubber::new(vec![known("r2-secret", &secret)]);
        let input = format!("a{secret}b {secret}{secret}");
        let (out, report) = scrub_str(&s, &input);
        // Exact occurrences are replaced even when glued to alphanumerics.
        assert_eq!(
            out,
            "a[REDACTED:r2-secret#1]b [REDACTED:r2-secret#1][REDACTED:r2-secret#1]"
        );
        assert_eq!(report.instances, 3);
        assert_eq!(report.unique, 1);
    }

    #[test]
    fn short_known_values_are_ignored() {
        let s = Scrubber::new(vec![known("secret", "FAKEFAKEFAKE123")]);
        let (out, report) = scrub_str(&s, "x FAKEFAKEFAKE123 y");
        assert_eq!(out, "x FAKEFAKEFAKE123 y");
        assert_eq!(report.instances, 0);
    }

    #[test]
    fn known_prefixes() {
        let secret = fake_hex();
        let s = Scrubber::new(vec![known("r2-secret", &secret)]);
        let p20 = &secret[..20];
        let p16 = &secret[..16];
        let p15 = &secret[..15];
        let (out, report) = scrub_str(&s, &format!("\"{p20}\" and {p16}… then {p15}."));
        assert_eq!(
            out,
            format!("\"[REDACTED:r2-secret#1]\" and [REDACTED:r2-secret#1]… then {p15}.")
        );
        assert_eq!(report.instances, 2);
        assert_eq!(report.unique, 1);
        // A prefix that the text extends with a different alphanumeric is a
        // different token, not a truncated paste.
        let other = format!("{p20}ZZZZ");
        let (out, report) = scrub_str(&s, &other);
        assert_eq!(out, other);
        assert_eq!(report.instances, 0);
        // At the very end of the input.
        let (out, _) = scrub_str(&s, &format!("tail {p20}"));
        assert_eq!(out, "tail [REDACTED:r2-secret#1]");
    }

    #[test]
    fn prefix_and_full_share_a_number() {
        let a = fake_hex();
        let b: String = (5..=8u8).map(|i| format!("{i:016x}")).collect();
        let s = Scrubber::new(vec![known("r2-secret", &a), known("r2-secret", &b)]);
        let input = format!("{} {} {a} {}", &b[..30], &a[..20], &b[..17]);
        let (out, report) = scrub_str(&s, &input);
        assert_eq!(
            out,
            "[REDACTED:r2-secret#1] [REDACTED:r2-secret#2] [REDACTED:r2-secret#2] [REDACTED:r2-secret#1]"
        );
        assert_eq!(report.by_kind["r2-secret"], (4, 2));
    }

    #[test]
    fn prefix_stops_at_non_alnum_inside_secret() {
        let secret = format!("{}-{}", rep(18, 'Q'), rep(20, 'R'));
        let s = Scrubber::new(vec![known("secret", &secret)]);
        // The text agrees up to `-RRR` then diverges with an alphanumeric, so
        // the longest acceptable prefix is the 18 Qs before the dash.
        let input = format!("{}-RRRX", rep(18, 'Q'));
        let (out, _) = scrub_str(&s, &input);
        assert_eq!(out, "[REDACTED:secret#1]-RRRX");
    }

    #[test]
    fn longest_match_wins() {
        let short = format!("FAKE{}", rep(20, 'K'));
        let long = format!("{short}LONGER{}", rep(10, 'Z'));
        let s = Scrubber::new(vec![known("short", &short), known("long", &long)]);
        let (out, report) = scrub_str(&s, &format!("{long} / {short} /"));
        // `short` exactly is also a valid prefix of `long` of the same
        // length; the exact value wins the tie.
        assert_eq!(out, "[REDACTED:long#1] / [REDACTED:short#1] /");
        assert_eq!(report.unique, 2);

        // A pattern match longer than a known value wins over it.
        let k = format!("cfat_{}", rep(20, 'A'));
        let s = Scrubber::new(vec![known("secret", &k)]);
        let (out, _) = scrub_str(&s, &format!("{k}BBBB"));
        assert_eq!(out, "[REDACTED:cloudflare-token#1]");
    }

    #[test]
    fn overlapping_matches_leave_nothing_behind() {
        let a = format!("{}{}", rep(16, 'M'), rep(16, 'N'));
        let b = format!("{}{}", rep(16, 'N'), rep(16, 'O'));
        let s = Scrubber::new(vec![known("a", &a), known("b", &b)]);
        let (out, report) = scrub_str(
            &s,
            &format!("<{}{}{}>", rep(16, 'M'), rep(16, 'N'), rep(16, 'O')),
        );
        assert_eq!(out, "<[REDACTED:a#1]>");
        assert_eq!(report.instances, 1);
    }

    #[test]
    fn pattern_that_is_known_takes_known_kind() {
        let token = format!("sk-ant-oat01-{}", rep(40, 'A'));
        let s = Scrubber::new(vec![known("my-token", &token)]);
        let other = format!("sk-ant-oat01-{}", rep(40, 'B'));
        let (out, report) = scrub_str(&s, &format!("{token} {other}"));
        assert_eq!(out, "[REDACTED:my-token#1] [REDACTED:claude-oauth#1]");
        assert_eq!(report.kinds(), "claude-oauth,my-token");
    }

    #[test]
    fn stable_numbering() {
        let s = Scrubber::new(Vec::new());
        let t = |c| format!("cfat_{}", rep(30, c));
        let g = format!("ghp_{}", rep(36, 'A'));
        let input = format!("{} {} {} {g} {} {}", t('A'), t('B'), t('A'), t('C'), t('B'));
        let (out, report) = scrub_str(&s, &input);
        assert_eq!(
            out,
            "[REDACTED:cloudflare-token#1] [REDACTED:cloudflare-token#2] \
             [REDACTED:cloudflare-token#1] [REDACTED:github-token#1] \
             [REDACTED:cloudflare-token#3] [REDACTED:cloudflare-token#2]"
        );
        assert_eq!(report.instances, 6);
        assert_eq!(report.unique, 4);
        assert_eq!(report.by_kind["cloudflare-token"], (5, 3));
        assert_eq!(report.by_kind["github-token"], (1, 1));
        // Numbering restarts for each input.
        let (out, _) = scrub_str(&s, &t('C'));
        assert_eq!(out, "[REDACTED:cloudflare-token#1]");
    }

    #[test]
    fn report_summary_and_kinds() {
        let s = Scrubber::new(Vec::new());
        let o = |c| format!("sk-ant-oat01-{}", rep(40, c));
        let cf = format!("cfat_{}", rep(30, 'A'));
        let input = format!("{} {} {} {} {cf} {cf} {cf}", o('A'), o('A'), o('B'), o('A'));
        let (_, report) = scrub_str(&s, &input);
        assert_eq!(report.instances, 7);
        assert_eq!(report.unique, 3);
        assert_eq!(
            report.summary(),
            "7 instances, 3 unique (claude-oauth:2, cloudflare-token:1)"
        );
        assert_eq!(report.kinds(), "claude-oauth,cloudflare-token");
        let empty = Report::default();
        assert_eq!(empty.summary(), "0 instances, 0 unique");
        assert_eq!(empty.kinds(), "");
    }

    #[test]
    fn private_key_blocks() {
        let s = Scrubber::new(Vec::new());
        let body = "FAKEKEYFAKEKEYFAKEKEYFAKEKEY+/=\nFAKEKEYFAKEKEY==";
        let real = format!(
            "before\n-----BEGIN RSA PRIVATE KEY-----\n{body}\n-----END RSA PRIVATE KEY-----\nafter"
        );
        let (out, report) = scrub_str(&s, &real);
        assert_eq!(out, "before\n[REDACTED:private-key#1]\nafter");
        assert_eq!(report.instances, 1);

        let escaped = format!(
            "{{\"k\":\"-----BEGIN OPENSSH PRIVATE KEY-----\\n{}\\n-----END OPENSSH PRIVATE KEY-----\\n\",\"x\":1}}",
            body.replace('\n', "\\n")
        );
        let (out, _) = scrub_str(&s, &escaped);
        assert_eq!(out, "{\"k\":\"[REDACTED:private-key#1]\\n\",\"x\":1}");

        let crlf = "-----BEGIN PRIVATE KEY-----\r\nFAKEKEY\r\n-----END PRIVATE KEY-----";
        let (out, _) = scrub_str(&s, crlf);
        assert_eq!(out, "[REDACTED:private-key#1]");

        // Two blocks stay two blocks (lazy body), with distinct numbers.
        let two = "-----BEGIN EC PRIVATE KEY-----\nAAAA\n-----END EC PRIVATE KEY----- mid \
             -----BEGIN EC PRIVATE KEY-----\nBBBB\n-----END EC PRIVATE KEY-----";
        let (out, report) = scrub_str(&s, two);
        assert_eq!(out, "[REDACTED:private-key#1] mid [REDACTED:private-key#2]");
        assert_eq!(report.unique, 2);

        // A truncated block (no END) is still redacted up to its body's end.
        let cut = "x -----BEGIN PRIVATE KEY-----\\nFAKEKEYFAKE\", \"y\": 2";
        let (out, _) = scrub_str(&s, cut);
        assert_eq!(out, "x [REDACTED:private-key#1]\", \"y\": 2");

        // A public key is not a private key.
        let public = "-----BEGIN PUBLIC KEY-----\nFAKE\n-----END PUBLIC KEY-----";
        let (out, _) = scrub_str(&s, public);
        assert_eq!(out, public);
    }

    #[test]
    fn works_on_non_utf8_bytes() {
        let secret = fake_hex();
        let s = Scrubber::new(vec![known("r2-secret", &secret)]);
        let mut input = vec![0xff, 0xfe, b' '];
        input.extend_from_slice(secret.as_bytes());
        input.extend_from_slice(&[0x80, b' ']);
        input.extend_from_slice(format!("ghp_{}", rep(36, 'A')).as_bytes());
        input.push(0xc3);
        let (out, report) = s.scrub(&input);
        let mut want = vec![0xff, 0xfe, b' '];
        want.extend_from_slice(b"[REDACTED:r2-secret#1]");
        want.extend_from_slice(&[0x80, b' ']);
        want.extend_from_slice(b"[REDACTED:github-token#1]");
        want.push(0xc3);
        assert_eq!(out, want);
        assert_eq!(s.scan(&input), report);
    }

    #[test]
    fn no_secrets_is_identity() {
        let s = Scrubber::new(vec![known("secret", &fake_hex())]);
        let input = "{\"type\":\"assistant\",\"text\":\"nothing to see, sk-ant- AKIA ghp_x\"}\n";
        let (out, report) = scrub_str(&s, input);
        assert_eq!(out, input);
        assert_eq!(report, Report::default());
        let (out, _) = s.scrub(b"");
        assert!(out.is_empty());
    }

    #[test]
    fn duplicate_known_values_keep_first_kind() {
        let v = fake_hex();
        let s = Scrubber::new(vec![known("first", &v), known("second", &v)]);
        let (out, _) = scrub_str(&s, &v);
        assert_eq!(out, "[REDACTED:first#1]");
    }

    #[test]
    fn env_file_kinds() {
        let dir = temp_dir("kinds");
        let id = rep(32, 'a');
        let sec = rep(64, 'b');
        let tok = format!("FAKE{}", rep(36, 'T'));
        let oauth = format!("sk-ant-oat01-{}", rep(40, 'A'));
        let text = format!(
            "# fake credentials for a test\n\
             export SILMARIL_CAS_KEY=\"{id}:{sec}\"\n\
             SILMARIL_CACHE_ACCESS_KEY_ID={}\n\
             SILMARIL_CACHE_SECRET_ACCESS_KEY='{}'\n\
             SILMARIL_CAS_API_TOKEN={tok}\n\
             CLAUDE_CODE_OAUTH_TOKEN={oauth}\n\
             SOME_OTHER_THING={}\n\
             SHORT_THING=tooShort\n\
             EMPTY=\n\
             \n\
             SILMARIL_CAS_ACCOUNT_ID={}\n\
             SILMARIL_CAS_ENDPOINT=https://{}.example.invalid\n\
             SILMARIL_CAS_BUCKET=cas-v1-bucket-name-long\n\
             SILMARIL_CAS_PREFIX=some/long/prefix/value\n\
             SILMARIL_CAS_REGION=auto-region-long-name\n",
            rep(32, 'c'),
            rep(64, 'd'),
            rep(20, 'e'),
            rep(32, 'f'),
            rep(32, 'f'),
        );
        let path = dir.join("fake.env");
        std::fs::write(&path, text).unwrap();
        let missing = dir.join("missing.env");
        let got = Scrubber::known_from_env_files(&[&path, &missing]);
        let pairs: Vec<(String, String)> = got.into_iter().map(|k| (k.kind, k.value)).collect();
        let derived = data_encoding::HEXLOWER.encode(&Sha256::digest(tok.as_bytes()));
        let want = vec![
            ("r2-access-key-id".to_owned(), id),
            ("r2-secret".to_owned(), sec),
            ("r2-access-key-id".to_owned(), rep(32, 'c')),
            ("r2-secret".to_owned(), rep(64, 'd')),
            ("cloudflare-token".to_owned(), tok),
            ("r2-secret".to_owned(), derived),
            ("claude-oauth".to_owned(), oauth),
            ("secret".to_owned(), rep(20, 'e')),
        ];
        assert_eq!(pairs, want);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn derived_r2_secret_is_sha256_hex() {
        let got = classify_env("X_API_TOKEN", "abc");
        assert_eq!(got.len(), 2);
        assert_eq!(
            got[1].value,
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn env_files_feed_the_scrubber() {
        let dir = temp_dir("feed");
        let id = rep(32, 'a');
        let sec = rep(64, 'b');
        let path = dir.join("cas.env");
        std::fs::write(&path, format!("SILMARIL_CAS_KEY={id}:{sec}\n")).unwrap();
        let s = Scrubber::new(Scrubber::known_from_env_files(&[&path]));
        let (out, report) = scrub_str(&s, &format!("id={id} key={}…", &sec[..24]));
        assert_eq!(
            out,
            "id=[REDACTED:r2-access-key-id#1] key=[REDACTED:r2-secret#1]…"
        );
        assert_eq!(report.unique, 2);
        assert!(Scrubber::known_from_env_files(&[&dir.join("nope.env")]).is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn default_secret_files_shape() {
        let files = Scrubber::default_secret_files();
        if files.is_empty() {
            return; // neither XDG_CONFIG_HOME nor HOME is set
        }
        let tails: Vec<String> = files
            .iter()
            .map(|p| {
                let n = p.components().count();
                p.components()
                    .skip(n - 2)
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join("/")
            })
            .collect();
        assert_eq!(
            tails,
            [
                "silmaril/cache.env",
                "silmaril/cas.env",
                "silmaril/r2.env",
                "claude/token.env"
            ]
        );
        let parent = files[0].parent().unwrap().parent().unwrap();
        assert!(files.iter().all(|f| f.starts_with(parent)));
    }

    /// Regression: pattern matches were searched non-overlapping, so a token
    /// starting inside an earlier match and running past it kept its tail.
    #[test]
    fn pattern_starting_inside_another_is_redacted() {
        let s = Scrubber::new(Vec::new());
        let tails = [
            format!("ghp_{}", rep(36, 'Z')),
            format!("github_pat_{}", rep(30, 'Z')),
            format!("sk-or-v1-{}", rep(40, 'f')),
        ];
        for tail in tails {
            let input = format!("x cfat_Q{tail} y");
            let (out, report) = scrub_str(&s, &input);
            assert!(!out.contains("ZZZZ") && !out.contains("ffff"), "{out}");
            assert!(
                out.starts_with("x [REDACTED:") && out.ends_with("] y"),
                "{out}"
            );
            assert_eq!(report.instances, 1);
        }
    }

    /// A fake secret with characters that JSON- and URL-encoding change.
    fn fake_awkward() -> String {
        "FAKE/secret+Value\"quoted\\slash=0123".to_owned()
    }

    /// Regression: only the literal bytes of a known value were searched, so
    /// its JSON-escaped, `\/`-escaped and percent-encoded spellings leaked
    /// past the first escaped character.
    #[test]
    fn escaped_known_values() {
        let v = fake_awkward();
        let s = Scrubber::new(vec![known("r2-secret", &v)]);
        let once = String::from_utf8(json_escape(v.as_bytes())).unwrap();
        let twice = String::from_utf8(json_escape(once.as_bytes())).unwrap();
        let slashed = once.replace('/', "\\/");
        let url_up = String::from_utf8(url_escape(v.as_bytes(), true)).unwrap();
        let url_lo = String::from_utf8(url_escape(v.as_bytes(), false)).unwrap();
        assert!(url_up.contains("%2F") && url_lo.contains("%2f"));
        for spelled in [&v, &once, &twice, &slashed, &url_up, &url_lo] {
            let input = format!("{{\"cmd\":\"curl -d k={spelled}&x=1\"}}");
            let (out, report) = scrub_str(&s, &input);
            assert_eq!(
                out, "{\"cmd\":\"curl -d k=[REDACTED:r2-secret#1]&x=1\"}",
                "spelling {spelled}"
            );
            assert_eq!(report.unique, 1);
        }
        // All spellings of one value share its number.
        let (out, report) = scrub_str(&s, &format!("{v} {once} {url_up}"));
        assert_eq!(
            out,
            "[REDACTED:r2-secret#1] [REDACTED:r2-secret#1] [REDACTED:r2-secret#1]"
        );
        assert_eq!(report.by_kind["r2-secret"], (3, 1));
    }

    /// Regression: a known value base64-encoded inside a larger buffer (an
    /// `Authorization: Basic` header, a Kubernetes secret, a tool result)
    /// went through untouched, at every byte alignment.
    #[test]
    fn base64_known_values_at_any_alignment() {
        let id = rep(32, 'a');
        let secret = fake_hex();
        let s = Scrubber::new(vec![
            known("r2-access-key-id", &id),
            known("r2-secret", &secret),
        ]);
        for lead in ["", "u", "us", "use", "user:"] {
            for enc in [&data_encoding::BASE64, &data_encoding::BASE64URL] {
                let raw = format!("{lead}{id}:{secret}!");
                let b64 = enc.encode(raw.as_bytes());
                let input = format!("Authorization: Basic {b64}\n");
                let (out, report) = scrub_str(&s, &input);
                // Nothing that encodes only the secret's bytes survives.
                for k in 0..3 {
                    let core = base64_core(secret.as_bytes(), k, enc);
                    let core = String::from_utf8(core).unwrap();
                    assert!(!out.contains(&core[..MIN_KNOWN]), "{lead:?}: {out}");
                }
                assert!(out.contains("[REDACTED:r2-secret#1]"), "{lead:?}: {out}");
                assert!(
                    out.contains("[REDACTED:r2-access-key-id#1]"),
                    "{lead:?}: {out}"
                );
                assert_eq!(report.unique, 2, "{lead:?}");
            }
        }
    }

    #[test]
    fn base64_core_is_the_stable_middle() {
        let v = b"FAKEFAKEFAKEFAKE";
        let enc = &data_encoding::BASE64;
        for k in 0..3 {
            let core = base64_core(v, k, enc);
            assert!(core.len() >= MIN_KNOWN);
            // Any neighbours at this alignment leave the core unchanged.
            for fill in [0u8, 0xff, b'x'] {
                let mut buf = vec![fill; k + 3];
                buf.extend_from_slice(v);
                buf.extend_from_slice(&[fill; 4]);
                let text = enc.encode(&buf);
                assert!(text.as_bytes().windows(core.len()).any(|w| w == core));
            }
        }
    }

    #[test]
    fn known_from_vars_classifies_like_env_files() {
        let tok = format!("FAKE{}", rep(36, 'T'));
        let got = Scrubber::known_from_vars([
            ("SILMARIL_CAS_API_TOKEN", tok.as_str()),
            ("SILMARIL_CAS_BUCKET", "a-bucket-name-that-is-long"),
        ]);
        assert_eq!(got.len(), 2);
        assert_eq!(got[0].kind, "cloudflare-token");
        assert_eq!(got[0].value, tok);
        assert_eq!(got[1].kind, "r2-secret");
    }

    /// Builds ~`size` bytes of synthetic JSONL with secrets sprinkled in.
    fn synthetic_jsonl(size: usize, known: &[Known]) -> Vec<u8> {
        let mut out = Vec::with_capacity(size + 512);
        let mut i = 0usize;
        while out.len() < size {
            let line = match i % 500 {
                0 => format!(
                    "{{\"n\":{i},\"t\":\"key {}\"}}\n",
                    known[i / 500 % known.len()].value
                ),
                250 => format!("{{\"n\":{i},\"t\":\"tok ghp_{}\"}}\n", rep(36, 'A')),
                _ => format!(
                    "{{\"n\":{i},\"type\":\"assistant\",\"text\":\"see https://github.com/x ghost sk-ant- AKIA -----BEGIN CERT {i:x} consectetur adipiscing elit sed do eiusmod tempor\"}}\n"
                ),
            };
            out.extend_from_slice(line.as_bytes());
            i += 1;
        }
        out
    }

    fn many_known() -> Vec<Known> {
        (0..48)
            .map(|i| known("secret", &format!("FAKE{i:04}{}", rep(56, 'x'))))
            .collect()
    }

    #[test]
    fn moderate_input_is_fast_enough() {
        let known = many_known();
        let s = Scrubber::new(known.clone());
        let input = synthetic_jsonl(2_000_000, &known);
        let t = Instant::now();
        let (out, report) = s.scrub(&input);
        let took = t.elapsed();
        assert!(report.instances > 0);
        assert!(!out.windows(8).any(|w| w == b"FAKE0000"));
        assert!(took.as_secs_f64() < 5.0, "2 MB took {took:?}");
    }

    /// 20 MB with 48 known values, prose that keeps hitting the detectors'
    /// literal prefilters (`gh`, `sk-`, `AKIA`, `-----BEGIN`). About 10 ms in
    /// release and well under a second in debug.
    #[test]
    fn large_input_is_fast() {
        let known = many_known();
        let s = Scrubber::new(known.clone());
        let input = synthetic_jsonl(20_000_000, &known);
        let t = Instant::now();
        let (_, report) = s.scrub(&input);
        let took = t.elapsed();
        assert!(report.instances > 500);
        eprintln!("20 MB scrubbed in {took:?}");
        assert_eq!(report.by_kind["secret"].1, 48);
        assert!(took.as_secs_f64() < 5.0, "20 MB took {took:?}");
    }
}

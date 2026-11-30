//! Content identifiers: CIDv1 with a BLAKE3 multihash (0x1e, 32-byte digest),
//! multibase base32 lowercase without padding (prefix `b`). Codec `raw`
//! (0x55, file blobs, `bafkr4i…`) or `dag-cbor` (0x71, BDASL records,
//! `bafyr4i…`).

use data_encoding::{BASE32_NOPAD, HEXLOWER, HEXLOWER_PERMISSIVE};
use std::fmt;

/// The multihash code of BLAKE3.
const BLAKE3: u8 = 0x1e;
/// The length of a BLAKE3 digest.
const DIGEST_LEN: u8 = 0x20;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Codec {
    Raw,
    DagCbor,
}

impl Codec {
    pub fn code(self) -> u8 {
        match self {
            Codec::Raw => 0x55,
            Codec::DagCbor => 0x71,
        }
    }

    fn from_code(code: u8) -> Option<Self> {
        match code {
            0x55 => Some(Codec::Raw),
            0x71 => Some(Codec::DagCbor),
            _ => None,
        }
    }
}

/// A BLAKE3 CID naming a CAS object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Cid {
    pub codec: Codec,
    pub digest: [u8; 32],
}

impl Cid {
    /// The raw CID of `bytes`.
    pub fn of(bytes: &[u8]) -> Self {
        Self::with_codec(Codec::Raw, bytes)
    }

    /// The CID of `bytes` under `codec`.
    pub fn with_codec(codec: Codec, bytes: &[u8]) -> Self {
        Cid {
            codec,
            digest: *blake3::hash(bytes).as_bytes(),
        }
    }

    /// The binary CID: `0x01 <codec> 0x1e 0x20` followed by the digest.
    pub fn to_bytes(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(36);
        out.extend_from_slice(&[0x01, self.codec.code(), BLAKE3, DIGEST_LEN]);
        out.extend_from_slice(&self.digest);
        out
    }

    /// Parses the binary form (exactly 36 bytes, as above).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 4 {
            return Err(format!("CID too short ({} bytes)", bytes.len()));
        }
        if bytes[0] == 0x12 && bytes[1] == 0x20 {
            return Err("CIDv0 (bare SHA-256 multihash) is not supported".into());
        }
        if bytes[0] != 0x01 {
            return Err(format!("unsupported CID version 0x{:02x}", bytes[0]));
        }
        let codec = Codec::from_code(bytes[1]).ok_or_else(|| {
            format!(
                "unsupported codec 0x{:02x} (expected raw 0x55 or dag-cbor 0x71)",
                bytes[1]
            )
        })?;
        if bytes[2] != BLAKE3 {
            return Err(format!(
                "unsupported multihash 0x{:02x} (expected blake3 0x1e)",
                bytes[2]
            ));
        }
        if bytes[3] != DIGEST_LEN {
            return Err(format!("BLAKE3 digest length {} (expected 32)", bytes[3]));
        }
        let rest = &bytes[4..];
        if rest.len() != 32 {
            return Err(format!("CID has {} digest bytes (expected 32)", rest.len()));
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(rest);
        Ok(Cid { codec, digest })
    }

    /// Parses a `b…` base32 CIDv1 (codec raw or dag-cbor, BLAKE3 multihash),
    /// a bare 64-character hex BLAKE3 digest (either case), or a bare
    /// 52-character lowercase base32 digest (as in object keys); the bare
    /// forms mean a raw CID. Anything else is an error describing what was wrong (CIDv0,
    /// another multibase, another hash, wrong digest length…).
    pub fn parse(text: &str) -> Result<Self, String> {
        if text.is_empty() {
            return Err("empty CID".into());
        }
        if text.len() == 64 && text.bytes().all(|b| b.is_ascii_hexdigit()) {
            let bytes = HEXLOWER_PERMISSIVE
                .decode(text.as_bytes())
                .map_err(|e| format!("invalid hex digest {text:?}: {e}"))?;
            let mut digest = [0u8; 32];
            digest.copy_from_slice(&bytes);
            return Ok(Cid {
                codec: Codec::Raw,
                digest,
            });
        }
        if text.len() == 52 && text.bytes().all(|b| matches!(b, b'a'..=b'z' | b'2'..=b'7')) {
            let upper = text.to_ascii_uppercase();
            if let Ok(bytes) = BASE32_NOPAD.decode(upper.as_bytes())
                && bytes.len() == 32
                && BASE32_NOPAD.encode(&bytes) == upper
            {
                let mut digest = [0u8; 32];
                digest.copy_from_slice(&bytes);
                return Ok(Cid {
                    codec: Codec::Raw,
                    digest,
                });
            }
        }
        if text.starts_with("Qm") && text.len() == 46 {
            return Err(format!(
                "{text:?} is a CIDv0 (SHA-256, base58btc); only BLAKE3 CIDv1 is supported"
            ));
        }
        let Some(body) = text.strip_prefix('b') else {
            let first = text.chars().next().unwrap_or_default();
            return Err(format!(
                "{text:?}: unsupported multibase prefix {first:?} (expected 'b', base32 lowercase, or 64 hex digits)"
            ));
        };
        if body.bytes().any(|b| b.is_ascii_uppercase()) {
            return Err(format!("{text:?}: base32 CIDs must be lowercase"));
        }
        let upper = body.to_ascii_uppercase();
        let bytes = BASE32_NOPAD
            .decode(upper.as_bytes())
            .map_err(|e| format!("{text:?}: invalid base32: {e}"))?;
        // Reject non-canonical encodings (non-zero trailing bits).
        if BASE32_NOPAD.encode(&bytes) != upper {
            return Err(format!("{text:?}: non-canonical base32"));
        }
        Self::from_bytes(&bytes).map_err(|e| format!("{text:?}: {e}"))
    }

    /// The digest as base32 lowercase without padding (52 characters).
    pub fn digest_base32(&self) -> String {
        BASE32_NOPAD.encode(&self.digest).to_ascii_lowercase()
    }

    /// The object key of these bytes in the store:
    /// `blake3/<base32 digest>/bytes`. It depends on the digest only, not the
    /// codec, so the same bytes are stored once however they are read; other
    /// facets of the same digest (e.g. a `proof`) can live beside `bytes`.
    pub fn object_key(&self) -> String {
        format!("blake3/{}/bytes", self.digest_base32())
    }

    /// Lowercase hex of the digest (the bare form `parse` accepts; library
    /// API, so far used only by tests).
    #[allow(dead_code)]
    pub fn hex(&self) -> String {
        HEXLOWER.encode(&self.digest)
    }
}

/// `b` + base32 lowercase, no padding, of [`Cid::to_bytes`].
impl fmt::Display for Cid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let encoded = BASE32_NOPAD.encode(&self.to_bytes()).to_ascii_lowercase();
        write!(f, "b{encoded}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EMPTY_HEX: &str = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262";

    #[test]
    fn codes() {
        assert_eq!(Codec::Raw.code(), 0x55);
        assert_eq!(Codec::DagCbor.code(), 0x71);
    }

    #[test]
    fn empty_input_raw() {
        let cid = Cid::of(b"");
        assert_eq!(cid.codec, Codec::Raw);
        assert_eq!(cid.hex(), EMPTY_HEX);
        let s = cid.to_string();
        assert!(s.starts_with("bafkr4i"), "{s}");
        assert_eq!(s.len(), 1 + 58); // 36 bytes -> 58 base32 chars
        assert_eq!(Cid::parse(&s).unwrap(), cid);
        // Object keys depend on the digest only.
        let b32 = cid.digest_base32();
        assert_eq!(b32.len(), 52);
        assert_eq!(cid.object_key(), format!("blake3/{b32}/bytes"));
        let as_cbor = Cid {
            codec: Codec::DagCbor,
            digest: cid.digest,
        };
        assert_eq!(as_cbor.object_key(), cid.object_key());
        assert_eq!(Cid::parse(&b32).unwrap(), cid);
    }

    /// Known-answer strings, computed independently (Python `base64.b32encode`
    /// of `01 <codec> 1e 20 ‖ BLAKE3("")`, lowercased, padding stripped).
    #[test]
    fn empty_input_known_strings() {
        assert_eq!(
            Cid::of(b"").to_string(),
            "bafkr4ifpcne3t5pzugtkaqcn5i3nzskjtpfslsnnyejlpte2spfoihzsmi"
        );
        assert_eq!(
            Cid::with_codec(Codec::DagCbor, b"").to_string(),
            "bafyr4ifpcne3t5pzugtkaqcn5i3nzskjtpfslsnnyejlpte2spfoihzsmi"
        );
    }

    #[test]
    fn empty_input_dag_cbor() {
        let cid = Cid::with_codec(Codec::DagCbor, b"");
        assert_eq!(cid.hex(), EMPTY_HEX);
        let s = cid.to_string();
        assert!(s.starts_with("bafyr4i"), "{s}");
        assert_eq!(Cid::parse(&s).unwrap(), cid);
        assert_ne!(cid, Cid::of(b""));
    }

    #[test]
    fn binary_form() {
        let cid = Cid::of(b"hello");
        let b = cid.to_bytes();
        assert_eq!(b.len(), 36);
        assert_eq!(&b[..4], &[0x01, 0x55, 0x1e, 0x20]);
        assert_eq!(&b[4..], blake3::hash(b"hello").as_bytes());
        assert_eq!(Cid::from_bytes(&b).unwrap(), cid);
    }

    #[test]
    fn from_bytes_rejects() {
        let good = Cid::of(b"x").to_bytes();
        assert!(Cid::from_bytes(&good[..35]).is_err());
        let mut long = good.clone();
        long.push(0);
        assert!(Cid::from_bytes(&long).is_err());
        let mut v = good.clone();
        v[0] = 0x02;
        assert!(Cid::from_bytes(&v).unwrap_err().contains("version"));
        let mut c = good.clone();
        c[1] = 0x70;
        assert!(Cid::from_bytes(&c).unwrap_err().contains("codec"));
        let mut h = good.clone();
        h[2] = 0x12;
        assert!(Cid::from_bytes(&h).unwrap_err().contains("multihash"));
        let mut l = good.clone();
        l[3] = 0x10;
        assert!(Cid::from_bytes(&l).unwrap_err().contains("length"));
        assert!(Cid::from_bytes(&[]).is_err());
        let v0 = [&[0x12u8, 0x20][..], &[0u8; 32]].concat();
        assert!(Cid::from_bytes(&v0).unwrap_err().contains("CIDv0"));
    }

    #[test]
    fn base32_round_trips() {
        for i in 0..64u32 {
            let data = i.to_le_bytes().repeat(i as usize);
            for codec in [Codec::Raw, Codec::DagCbor] {
                let cid = Cid::with_codec(codec, &data);
                let s = cid.to_string();
                assert!(s.starts_with('b'));
                assert_eq!(s, s.to_ascii_lowercase());
                assert!(!s.contains('='));
                assert_eq!(Cid::parse(&s).unwrap(), cid);
            }
        }
    }

    #[test]
    fn parse_bare_hex() {
        let lower = Cid::parse(EMPTY_HEX).unwrap();
        assert_eq!(lower, Cid::of(b""));
        let upper = Cid::parse(&EMPTY_HEX.to_ascii_uppercase()).unwrap();
        assert_eq!(upper, lower);
        let mut mixed = EMPTY_HEX.to_string();
        mixed.replace_range(0..2, "AF");
        assert_eq!(Cid::parse(&mixed).unwrap(), lower);
        // Wrong length hex is not a digest.
        assert!(Cid::parse(&EMPTY_HEX[..63]).is_err());
        assert!(Cid::parse(&format!("{EMPTY_HEX}0")).is_err());
    }

    #[test]
    fn parse_rejects_cidv0() {
        let e = Cid::parse("QmYwAPJzv5CZsnA625s3Xf2nemtYgPpHdWEz79ojWnPbdG").unwrap_err();
        assert!(e.contains("CIDv0"), "{e}");
    }

    #[test]
    fn parse_rejects_other_multibases() {
        let s = Cid::of(b"").to_string();
        let upper = format!("B{}", s[1..].to_ascii_uppercase());
        assert!(Cid::parse(&upper).unwrap_err().contains("multibase"));
        assert!(Cid::parse("zb2rhe5P4gXftAwvA4eXQ5HJwsER2owDyS9sKaQRRVQPn93bA").is_err());
        assert!(
            Cid::parse("mAVUeIK8TSbn1")
                .unwrap_err()
                .contains("multibase")
        );
        assert!(Cid::parse("").is_err());
        // 'b' prefix but uppercase body.
        let mixed = format!("b{}", s[1..].to_ascii_uppercase());
        assert!(Cid::parse(&mixed).unwrap_err().contains("lowercase"));
        // Invalid base32 characters.
        assert!(Cid::parse("bafkr4i!!!").is_err());
        assert!(Cid::parse("b").is_err());
    }

    fn b32(bytes: &[u8]) -> String {
        format!("b{}", BASE32_NOPAD.encode(bytes).to_ascii_lowercase())
    }

    #[test]
    fn parse_rejects_other_codecs_and_hashes() {
        let digest = [7u8; 32];
        // dag-pb codec.
        let pb = [&[0x01u8, 0x70, 0x1e, 0x20][..], &digest].concat();
        assert!(Cid::parse(&b32(&pb)).unwrap_err().contains("codec"));
        // sha2-256 multihash, raw codec ("bafkrei…").
        let sha = [&[0x01u8, 0x55, 0x12, 0x20][..], &digest].concat();
        let s = b32(&sha);
        assert!(s.starts_with("bafkrei"));
        assert!(Cid::parse(&s).unwrap_err().contains("multihash"));
        // Truncated BLAKE3 digest.
        let short = [&[0x01u8, 0x55, 0x1e, 0x10][..], &digest[..16]].concat();
        assert!(Cid::parse(&b32(&short)).unwrap_err().contains("length"));
        // Right header, digest too short.
        let trunc = [&[0x01u8, 0x55, 0x1e, 0x20][..], &digest[..31]].concat();
        assert!(Cid::parse(&b32(&trunc)).is_err());
    }

    #[test]
    fn parse_rejects_non_canonical_base32() {
        let s = Cid::of(b"").to_string();
        // 36 bytes = 288 bits; 58 chars = 290 bits, so 2 trailing bits must be 0.
        let last = s.chars().last().unwrap();
        let idx = "abcdefghijklmnopqrstuvwxyz234567".find(last).unwrap();
        assert_eq!(idx & 0b11, 0);
        let alt = "abcdefghijklmnopqrstuvwxyz234567".as_bytes()[idx | 1] as char;
        let bad = format!("{}{alt}", &s[..s.len() - 1]);
        assert!(Cid::parse(&bad).is_err());
    }
}

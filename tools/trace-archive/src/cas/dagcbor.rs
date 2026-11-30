//! A minimal deterministic DAG-CBOR (DRISL-style) encoder and decoder for
//! BDASL records, to be replaced by the Covalence library later.
//!
//! Rules: definite lengths only; shortest-form integer heads; map keys are
//! text strings, unique, sorted by encoded length then bytewise (the
//! `length-first` order of `Silmaril/Formats/Cbor/EncodingLengthFirst.lean`);
//! no floats, no undefined, no tags other than 42; CIDs are tag 42 over a
//! byte string `0x00 ‖ binary CID`. Integers are within signed 64-bit range.

use super::cid::Cid;
#[cfg(test)]
use super::cid::Codec;
use data_encoding::BASE64_NOPAD;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Value>),
    /// Keys are kept in a BTreeMap for uniqueness; the encoder re-sorts them
    /// length-first.
    Map(BTreeMap<String, Value>),
    Link(Cid),
}

/// The tag number of a CID link.
const CID_TAG: u64 = 42;
/// Nesting limit for decoding, so hostile input cannot overflow the stack.
const MAX_DEPTH: usize = 256;

fn write_head(out: &mut Vec<u8>, major: u8, n: u64) {
    let m = major << 5;
    if n < 24 {
        out.push(m | n as u8);
    } else if n <= u8::MAX as u64 {
        out.extend_from_slice(&[m | 24, n as u8]);
    } else if n <= u16::MAX as u64 {
        out.push(m | 25);
        out.extend_from_slice(&(n as u16).to_be_bytes());
    } else if n <= u32::MAX as u64 {
        out.push(m | 26);
        out.extend_from_slice(&(n as u32).to_be_bytes());
    } else {
        out.push(m | 27);
        out.extend_from_slice(&n.to_be_bytes());
    }
}

/// Length-first key order: shorter keys first, then bytewise. For text keys
/// the encoded length is monotone in the byte length, so this is the order of
/// the encoded keys.
fn key_order(a: &str, b: &str) -> std::cmp::Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.as_bytes().cmp(b.as_bytes()))
}

fn encode_into(out: &mut Vec<u8>, value: &Value) {
    match value {
        Value::Null => out.push(0xf6),
        Value::Bool(false) => out.push(0xf4),
        Value::Bool(true) => out.push(0xf5),
        Value::Int(i) => {
            if *i >= 0 {
                write_head(out, 0, *i as u64);
            } else {
                // -1 - i, computed without overflow for i64::MIN.
                write_head(out, 1, !(*i as u64));
            }
        }
        Value::Bytes(b) => {
            write_head(out, 2, b.len() as u64);
            out.extend_from_slice(b);
        }
        Value::Text(t) => {
            write_head(out, 3, t.len() as u64);
            out.extend_from_slice(t.as_bytes());
        }
        Value::Array(items) => {
            write_head(out, 4, items.len() as u64);
            for item in items {
                encode_into(out, item);
            }
        }
        Value::Map(map) => {
            write_head(out, 5, map.len() as u64);
            let mut entries: Vec<_> = map.iter().collect();
            entries.sort_by(|a, b| key_order(a.0, b.0));
            for (k, v) in entries {
                write_head(out, 3, k.len() as u64);
                out.extend_from_slice(k.as_bytes());
                encode_into(out, v);
            }
        }
        Value::Link(cid) => {
            write_head(out, 6, CID_TAG);
            let bytes = cid.to_bytes();
            write_head(out, 2, bytes.len() as u64 + 1);
            out.push(0x00);
            out.extend_from_slice(&bytes);
        }
    }
}

/// Canonical encoding.
pub fn encode(value: &Value) -> Vec<u8> {
    let mut out = Vec::new();
    encode_into(&mut out, value);
    out
}

struct Decoder<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Decoder<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(n)
            .filter(|&end| end <= self.bytes.len())
            .ok_or_else(|| {
                format!(
                    "unexpected end of input at offset {} (need {n} more bytes)",
                    self.pos
                )
            })?;
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    /// Reads a head, returning (major, info, argument). For major 7 the
    /// argument is the additional info itself; floats and other simple values
    /// are rejected by the caller.
    fn head(&mut self) -> Result<(u8, u64), String> {
        let at = self.pos;
        let initial = self.take(1)?[0];
        let major = initial >> 5;
        let info = initial & 0x1f;
        if major == 7 {
            return Ok((7, info as u64));
        }
        let n = match info {
            0..=23 => info as u64,
            24 => {
                let n = self.take(1)?[0] as u64;
                if n < 24 {
                    return Err(format!("non-shortest head at offset {at}"));
                }
                n
            }
            25 => {
                let b = self.take(2)?;
                let n = u16::from_be_bytes([b[0], b[1]]) as u64;
                if n <= u8::MAX as u64 {
                    return Err(format!("non-shortest head at offset {at}"));
                }
                n
            }
            26 => {
                let b = self.take(4)?;
                let n = u32::from_be_bytes([b[0], b[1], b[2], b[3]]) as u64;
                if n <= u16::MAX as u64 {
                    return Err(format!("non-shortest head at offset {at}"));
                }
                n
            }
            27 => {
                let b = self.take(8)?;
                let n = u64::from_be_bytes(b.try_into().expect("8 bytes"));
                if n <= u32::MAX as u64 {
                    return Err(format!("non-shortest head at offset {at}"));
                }
                n
            }
            31 => return Err(format!("indefinite length at offset {at}")),
            _ => return Err(format!("reserved additional info {info} at offset {at}")),
        };
        Ok((major, n))
    }

    fn len(&self, n: u64) -> Result<usize, String> {
        usize::try_from(n)
            .ok()
            .filter(|&n| n <= self.bytes.len() - self.pos)
            .ok_or_else(|| format!("length {n} at offset {} exceeds the input", self.pos))
    }

    fn text(&mut self, n: u64) -> Result<String, String> {
        let at = self.pos;
        let n = self.len(n)?;
        let raw = self.take(n)?;
        std::str::from_utf8(raw)
            .map(str::to_owned)
            .map_err(|e| format!("invalid UTF-8 in text string at offset {at}: {e}"))
    }

    fn value(&mut self, depth: usize) -> Result<Value, String> {
        if depth > MAX_DEPTH {
            return Err(format!("nesting deeper than {MAX_DEPTH}"));
        }
        let at = self.pos;
        let (major, n) = self.head()?;
        match major {
            0 => i64::try_from(n)
                .map(Value::Int)
                .map_err(|_| format!("integer {n} at offset {at} exceeds 64-bit signed range")),
            1 => i64::try_from(n)
                .map(|m| Value::Int(-1 - m))
                .map_err(|_| format!("integer -1-{n} at offset {at} exceeds 64-bit signed range")),
            2 => {
                let n = self.len(n)?;
                Ok(Value::Bytes(self.take(n)?.to_vec()))
            }
            3 => Ok(Value::Text(self.text(n)?)),
            4 => {
                // Each item takes at least one byte.
                let n = self.len(n)?;
                let mut items = Vec::with_capacity(n);
                for _ in 0..n {
                    items.push(self.value(depth + 1)?);
                }
                Ok(Value::Array(items))
            }
            5 => {
                let n = self.len(n)?;
                let mut map = BTreeMap::new();
                let mut prev: Option<String> = None;
                for _ in 0..n {
                    let key_at = self.pos;
                    let (km, kn) = self.head()?;
                    if km != 3 {
                        return Err(format!("map key at offset {key_at} is not a text string"));
                    }
                    let key = self.text(kn)?;
                    if let Some(p) = &prev {
                        match key_order(p, &key) {
                            std::cmp::Ordering::Less => {}
                            std::cmp::Ordering::Equal => {
                                return Err(format!(
                                    "duplicate map key {key:?} at offset {key_at}"
                                ));
                            }
                            std::cmp::Ordering::Greater => {
                                return Err(format!(
                                    "map key {key:?} at offset {key_at} is out of length-first order"
                                ));
                            }
                        }
                    }
                    let v = self.value(depth + 1)?;
                    map.insert(key.clone(), v);
                    prev = Some(key);
                }
                Ok(Value::Map(map))
            }
            6 => {
                if n != CID_TAG {
                    return Err(format!("unsupported tag {n} at offset {at}"));
                }
                let inner_at = self.pos;
                let (bm, bn) = self.head()?;
                if bm != 2 {
                    return Err(format!("tag 42 at offset {at} does not wrap a byte string"));
                }
                let bn = self.len(bn)?;
                let raw = self.take(bn)?;
                match raw.split_first() {
                    Some((0x00, cid)) => Cid::from_bytes(cid)
                        .map(Value::Link)
                        .map_err(|e| format!("bad CID at offset {inner_at}: {e}")),
                    _ => Err(format!(
                        "CID at offset {inner_at} lacks the 0x00 multibase prefix"
                    )),
                }
            }
            7 => match n {
                20 => Ok(Value::Bool(false)),
                21 => Ok(Value::Bool(true)),
                22 => Ok(Value::Null),
                23 => Err(format!("undefined at offset {at}")),
                25..=27 => Err(format!("float at offset {at}")),
                31 => Err(format!("break / indefinite length at offset {at}")),
                _ => Err(format!("unsupported simple value at offset {at}")),
            },
            _ => unreachable!("major type is 3 bits"),
        }
    }
}

/// Strict decoding: rejects non-canonical input (non-shortest heads,
/// indefinite lengths, unsorted or duplicate keys, floats, other tags,
/// trailing bytes, invalid UTF-8), so `encode(decode(b)?) == b`.
pub fn decode(bytes: &[u8]) -> Result<Value, String> {
    let mut d = Decoder { bytes, pos: 0 };
    let v = d.value(0)?;
    if d.pos != bytes.len() {
        return Err(format!(
            "{} trailing bytes at offset {}",
            bytes.len() - d.pos,
            d.pos
        ));
    }
    Ok(v)
}

/// Encodes and returns the dag-cbor CID together with the bytes.
#[cfg(test)]
pub fn encode_with_cid(value: &Value) -> (Cid, Vec<u8>) {
    let bytes = encode(value);
    (Cid::with_codec(Codec::DagCbor, &bytes), bytes)
}

/// A JSON rendering for humans and `trace-archive traces show`: links as
/// `{"/": "<cid>"}`, bytes as `{"/": {"bytes": "<base64 no pad>"}}` (DAG-JSON).
pub fn to_json(value: &Value) -> serde_json::Value {
    use serde_json::{Value as J, json};
    match value {
        Value::Null => J::Null,
        Value::Bool(b) => J::Bool(*b),
        Value::Int(i) => J::from(*i),
        Value::Bytes(b) => json!({ "/": { "bytes": BASE64_NOPAD.encode(b) } }),
        Value::Text(t) => J::String(t.clone()),
        Value::Array(items) => J::Array(items.iter().map(to_json).collect()),
        Value::Map(map) => J::Object(map.iter().map(|(k, v)| (k.clone(), to_json(v))).collect()),
        Value::Link(cid) => json!({ "/": cid.to_string() }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use data_encoding::HEXLOWER;

    fn hex(b: &[u8]) -> String {
        HEXLOWER.encode(b)
    }

    fn unhex(s: &str) -> Vec<u8> {
        HEXLOWER.decode(s.as_bytes()).unwrap()
    }

    fn map(entries: &[(&str, Value)]) -> Value {
        Value::Map(
            entries
                .iter()
                .map(|(k, v)| (k.to_string(), v.clone()))
                .collect(),
        )
    }

    fn round_trip(v: &Value) -> Vec<u8> {
        let b = encode(v);
        assert_eq!(&decode(&b).unwrap(), v, "decode of {}", hex(&b));
        b
    }

    #[test]
    fn known_map_encoding() {
        let v = map(&[
            ("a", Value::Int(1)),
            ("bb", Value::Array(vec![Value::Bool(true), Value::Null])),
        ]);
        assert_eq!(
            hex(&round_trip(&v)),
            "a2616101626262 82f5f6".replace(' ', "")
        );
    }

    #[test]
    fn length_first_key_order() {
        let v = map(&[
            ("aa", Value::Int(1)),
            ("z", Value::Int(2)),
            ("b", Value::Int(3)),
        ]);
        // "b" < "z" < "aa".
        assert_eq!(hex(&round_trip(&v)), "a3616203617a0262616101");
        // Bytewise order would put "aa" first; reject it.
        assert!(
            decode(&unhex("a26261610161 7a02".replace(' ', "").as_str()))
                .unwrap_err()
                .contains("order")
        );
    }

    #[test]
    fn scalars() {
        assert_eq!(hex(&round_trip(&Value::Null)), "f6");
        assert_eq!(hex(&round_trip(&Value::Bool(false))), "f4");
        assert_eq!(hex(&round_trip(&Value::Bool(true))), "f5");
        assert_eq!(hex(&round_trip(&Value::Text(String::new()))), "60");
        assert_eq!(hex(&round_trip(&Value::Text("é".into()))), "62c3a9");
        assert_eq!(hex(&round_trip(&Value::Bytes(vec![1, 2]))), "420102");
        assert_eq!(hex(&round_trip(&Value::Array(vec![]))), "80");
        assert_eq!(hex(&round_trip(&Value::Map(BTreeMap::new()))), "a0");
    }

    #[test]
    fn integer_heads() {
        let cases: &[(i64, &str)] = &[
            (0, "00"),
            (23, "17"),
            (24, "1818"),
            (255, "18ff"),
            (256, "190100"),
            (65535, "19ffff"),
            (65536, "1a00010000"),
            (u32::MAX as i64, "1affffffff"),
            (1 << 32, "1b0000000100000000"),
            (i64::MAX, "1b7fffffffffffffff"),
            (-1, "20"),
            (-24, "37"),
            (-25, "3818"),
            (-256, "38ff"),
            (-257, "390100"),
            (-65536, "39ffff"),
            (-65537, "3a00010000"),
            (-(1 << 32), "3affffffff"),
            (-(1 << 32) - 1, "3b0000000100000000"),
            (i64::MIN, "3b7fffffffffffffff"),
        ];
        for (n, h) in cases {
            assert_eq!(hex(&round_trip(&Value::Int(*n))), *h, "{n}");
        }
        // Lengths use the same heads.
        let s = "x".repeat(24);
        assert_eq!(&hex(&round_trip(&Value::Text(s)))[..4], "7818");
        let b = vec![0u8; 256];
        assert_eq!(&hex(&round_trip(&Value::Bytes(b)))[..6], "590100");
    }

    #[test]
    fn integers_out_of_range() {
        assert!(
            decode(&unhex("1b8000000000000000"))
                .unwrap_err()
                .contains("range")
        );
        assert!(
            decode(&unhex("3b8000000000000000"))
                .unwrap_err()
                .contains("range")
        );
    }

    #[test]
    fn rejects_non_shortest_heads() {
        for h in [
            "1817",
            "190017",
            "1900ff",
            "1a0000ffff",
            "1b00000000ffffffff",
            "3817",
            "7801",
            "980100",
        ] {
            let e = decode(&unhex(h)).unwrap_err();
            assert!(e.contains("non-shortest"), "{h}: {e}");
        }
    }

    #[test]
    fn link_tag_42() {
        let cid = Cid::of(b"");
        let b = round_trip(&Value::Link(cid));
        let expect = format!("d82a5825 00{}", hex(&cid.to_bytes())).replace(' ', "");
        assert_eq!(hex(&b), expect);
        // Missing 0x00 prefix.
        let no_prefix = format!("d82a5824{}", hex(&cid.to_bytes()));
        assert!(decode(&unhex(&no_prefix)).unwrap_err().contains("0x00"));
        // Tag over a text string.
        assert!(decode(&unhex("d82a6161")).is_err());
        // Other tags.
        assert!(decode(&unhex("c11a00000000")).unwrap_err().contains("tag"));
        // Non-shortest tag head.
        let long_tag = format!("d9002a5825 00{}", hex(&cid.to_bytes())).replace(' ', "");
        assert!(
            decode(&unhex(&long_tag))
                .unwrap_err()
                .contains("non-shortest")
        );
        // A sha2-256 CID inside the tag.
        let mut sha = cid.to_bytes();
        sha[2] = 0x12;
        let bad = format!("d82a582500{}", hex(&sha));
        assert!(decode(&unhex(&bad)).is_err());
    }

    #[test]
    fn rejects_unsorted_and_duplicate_keys() {
        // {"b":1,"a":2}
        assert!(
            decode(&unhex("a2616201616102"))
                .unwrap_err()
                .contains("order")
        );
        // {"a":1,"a":2}
        assert!(
            decode(&unhex("a2616101616102"))
                .unwrap_err()
                .contains("duplicate")
        );
        // Non-text key {1: 2}
        assert!(decode(&unhex("a10102")).unwrap_err().contains("text"));
    }

    #[test]
    fn rejects_floats_and_simple_values() {
        for h in ["f93c00", "fa3f800000", "fb3ff0000000000000"] {
            assert!(decode(&unhex(h)).unwrap_err().contains("float"), "{h}");
        }
        assert!(decode(&unhex("f7")).unwrap_err().contains("undefined"));
        assert!(decode(&unhex("f0")).is_err());
        assert!(decode(&unhex("f820")).is_err());
        assert!(decode(&unhex("ff")).is_err());
    }

    #[test]
    fn rejects_indefinite_lengths() {
        for h in ["5f4101ff", "7f6161ff", "9f01ff", "bf616101ff"] {
            assert!(decode(&unhex(h)).unwrap_err().contains("indefinite"), "{h}");
        }
        // Reserved additional info.
        assert!(decode(&unhex("1c")).unwrap_err().contains("reserved"));
    }

    #[test]
    fn rejects_trailing_and_truncated() {
        assert!(decode(&unhex("f6f6")).unwrap_err().contains("trailing"));
        assert!(decode(&unhex("")).is_err());
        assert!(decode(&unhex("19ff")).is_err());
        assert!(decode(&unhex("430102")).is_err());
        assert!(decode(&unhex("8201")).is_err());
        // Huge declared length must not allocate.
        assert!(
            decode(&unhex("9b0000000100000000"))
                .unwrap_err()
                .contains("exceeds")
        );
        assert!(decode(&unhex("5b7fffffffffffffff")).is_err());
    }

    #[test]
    fn rejects_invalid_utf8() {
        assert!(decode(&unhex("62c328")).unwrap_err().contains("UTF-8"));
        assert!(decode(&unhex("a162c32801")).unwrap_err().contains("UTF-8"));
    }

    #[test]
    fn rejects_deep_nesting() {
        let deep = vec![0x81u8; MAX_DEPTH + 2];
        let mut b = deep.clone();
        b.push(0xf6);
        assert!(decode(&b).unwrap_err().contains("nesting"));
        let mut ok = vec![0x81u8; 10];
        ok.push(0xf6);
        assert_eq!(encode(&decode(&ok).unwrap()), ok);
    }

    #[test]
    fn encode_decode_identity() {
        let record = map(&[
            ("$type", Value::Text("vc.cov.traces.snapshot".into())),
            (
                "files",
                Value::Array(vec![map(&[
                    ("path", Value::Text("main.jsonl".into())),
                    ("blob", Value::Link(Cid::of(b"blob"))),
                    ("size", Value::Int(4)),
                ])]),
            ),
            ("negative", Value::Int(-70000)),
            ("bytes", Value::Bytes((0..=255).collect())),
            ("", Value::Null),
        ]);
        let b = round_trip(&record);
        assert_eq!(encode(&decode(&b).unwrap()), b);
        let (cid, b2) = encode_with_cid(&record);
        assert_eq!(b2, b);
        assert_eq!(cid.codec, Codec::DagCbor);
        assert_eq!(cid, Cid::with_codec(Codec::DagCbor, &b));
        assert!(cid.to_string().starts_with("bafyr4i"));
        // Byte-level identity for a few hand-written canonical inputs.
        for h in ["a0", "80", "a3616203617a0262616101", "8301820203820405"] {
            assert_eq!(hex(&encode(&decode(&unhex(h)).unwrap())), h);
        }
    }

    #[test]
    fn json_rendering() {
        let cid = Cid::of(b"");
        let v = map(&[
            ("a", Value::Int(-3)),
            ("b", Value::Bytes(vec![0xde, 0xad, 0xbe, 0xef, 0x01])),
            ("l", Value::Link(cid)),
            (
                "t",
                Value::Array(vec![
                    Value::Text("x".into()),
                    Value::Bool(true),
                    Value::Null,
                ]),
            ),
            ("e", Value::Bytes(vec![])),
        ]);
        let j = to_json(&v);
        assert_eq!(
            j,
            serde_json::json!({
                "a": -3,
                "b": { "/": { "bytes": "3q2+7wE" } },
                "l": { "/": cid.to_string() },
                "t": ["x", true, null],
                "e": { "/": { "bytes": "" } },
            })
        );
        assert_eq!(to_json(&Value::Int(i64::MIN)), serde_json::json!(i64::MIN));
    }
}

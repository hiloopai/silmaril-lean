use covalence_lib_cid::{Bdasl, Cid, Codec, Fact, Format, HashFn};
use covalence_lib_dasl::{DecodeProfile, Value};
use miette::{IntoDiagnostic, Result, bail};

pub type Link = Cid<Bdasl>;
pub const SNAPSHOT: &str = "vc.cov.silmaril.project.snapshot.v1";
pub const INDEXES: [&str; 8] = [
    "artifacts",
    "artifact_paths",
    "derivations",
    "objects",
    "problems",
    "answers",
    "edges",
    "markings",
];

pub fn map<const N: usize>(fields: [(&str, Value); N]) -> Value {
    covalence_cas_trait::map(fields)
}

pub fn string(s: impl Into<String>) -> Value {
    Value::String(s.into())
}

pub fn encode(value: &Value) -> Result<(Link, Vec<u8>)> {
    let bytes = value
        .encode_with_profile(DecodeProfile::Bdasl)
        .into_diagnostic()?;
    Ok((Link::of(Codec::Drisl, HashFn::Blake3, &bytes), bytes))
}

pub fn decode(cid: Link, bytes: &[u8]) -> Result<Value> {
    if cid.format() != Format::DRISL_BLAKE3 {
        bail!("expected DRISL/BLAKE3 CID, got {cid}");
    }
    let fact = Fact::new(cid, bytes.to_vec().into()).into_diagnostic()?;
    Value::from_fact_with_profile(&fact, DecodeProfile::Bdasl).into_diagnostic()
}

pub fn link(value: &Value) -> Result<Link> {
    match value {
        Value::Link(cid) => Ok(*cid),
        _ => bail!("expected native DRISL link"),
    }
}

pub fn key(key: &str) -> Result<covalence_lib_data::Bytes> {
    if key.is_empty() || key.chars().any(char::is_control) {
        bail!("project index key must be printable UTF-8: {key:?}");
    }
    Ok(key.as_bytes().to_vec().into())
}

pub fn json(value: serde_json::Value) -> Result<Value> {
    use serde_json::Value as J;
    Ok(match value {
        J::Null => Value::Null,
        J::Bool(v) => Value::Bool(v),
        J::Number(v) => Value::Integer(
            v.as_i64()
                .ok_or_else(|| miette::miette!("expected i64, got {v}"))?,
        ),
        J::String(v) => Value::String(v),
        J::Array(v) => Value::List(v.into_iter().map(json).collect::<Result<_>>()?),
        J::Object(v) => Value::Map(
            v.into_iter()
                .filter(|(_, v)| !v.is_null())
                .map(|(k, v)| Ok((k, json(v)?)))
                .collect::<Result<_>>()?,
        ),
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use covalence_cas_memory::MemoryCas;
    use covalence_cas_prolly::Map;
    use covalence_lib_cid::Blake3;

    use super::*;

    #[test]
    fn golden_vectors() {
        let golden: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../../docs/schemas/silmaril-cas-golden-vectors.v1.json"
        ))
        .unwrap();
        let cas = Arc::new(MemoryCas::default());
        let root = Map::empty(cas.clone()).unwrap().root();
        let value = super::super::store::record(cas.as_ref(), root).unwrap();
        let expected = [
            "empty_lexicon_prolly_map",
            "project_ok_snapshot",
            "project_ok_projection",
            "trust_core_v1",
            "project_ok_site",
            "project_ok_site_xorb",
        ];
        let vectors = golden["vectors"].as_array().unwrap();
        assert_eq!(
            vectors
                .iter()
                .map(|vector| vector["kind"].as_str().unwrap())
                .collect::<Vec<_>>(),
            expected
        );
        for vector in vectors {
            let kind = vector["kind"].as_str().unwrap();
            let bytes = data_encoding::HEXLOWER
                .decode(vector["cbor_hex"].as_str().unwrap().as_bytes())
                .unwrap();
            let cid = vector["drisl_cid"].as_str().unwrap().parse().unwrap();
            let record = decode(cid, &bytes).unwrap();
            assert_eq!(encode(&record).unwrap(), (cid, bytes.clone()), "{kind}");
            assert_eq!(Blake3::of(&bytes).to_string(), vector["raw_cid"], "{kind}");
            match kind {
                "empty_lexicon_prolly_map" => {
                    assert_eq!(cid, root);
                    assert_eq!(record, value);
                }
                _ => {
                    let Value::Map(record) = record else {
                        panic!("expected {kind} map")
                    };
                    let expected = match kind {
                        "project_ok_snapshot" => "vc.cov.silmaril.project.snapshot.v1",
                        "project_ok_projection" => "vc.cov.silmaril.project.projection.v1",
                        "trust_core_v1" => "vc.cov.silmaril.project.trust.v1",
                        "project_ok_site" | "project_ok_site_xorb" => super::super::site::SITE,
                        _ => unreachable!(),
                    };
                    assert_eq!(record["$type"], string(expected));
                }
            }
            let mut tampered = bytes;
            tampered[0] ^= 1;
            assert!(decode(cid, &tampered).is_err(), "{kind}");
        }
        for vector in golden["negative"].as_array().unwrap() {
            let bytes = data_encoding::HEXLOWER
                .decode(vector["cbor_hex"].as_str().unwrap().as_bytes())
                .unwrap();
            let cid = Link::of(Codec::Drisl, HashFn::Blake3, &bytes);
            assert!(decode(cid, &bytes).is_err(), "{}", vector["kind"]);
        }
        let link = Value::Link(root);
        assert!(
            Value::decode_with_profile(&link.encode().unwrap(), DecodeProfile::Strict).is_err()
        );
    }
}

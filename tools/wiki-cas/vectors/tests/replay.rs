//! Replays `data/*.json` through covalence-lib-dasl and covalence-lib-cid.

use std::{collections::BTreeMap, fs, path::Path};

use covalence_lib_dasl::{Error as Dasl, MAX_DEPTH, Value};
use serde_json::Value as Json;
use wiki_vectors::{
    PROFILE_MAX_DEPTH, ReplayError, decode_hex,
    lexicon::{Catalogue, Invalid},
    nesting_depth, raw_cid, replay, replay_block,
};

fn data(name: &str) -> Json {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("data")
        .join(name);
    serde_json::from_str(&fs::read_to_string(&path).expect("vector file")).expect("vector JSON")
}

fn vectors(doc: &Json) -> &[Json] {
    let vectors = doc["vectors"].as_array().expect("vectors");
    assert_eq!(
        Some(vectors.len() as u64),
        doc["provenance"]["count"].as_u64(),
        "vector count"
    );
    vectors
}

fn field<'a>(vector: &'a Json, key: &str) -> &'a str {
    vector[key]
        .as_str()
        .unwrap_or_else(|| panic!("{key} in {vector}"))
}

fn bytes(vector: &Json) -> Vec<u8> {
    decode_hex(field(vector, "bytes")).expect("hex bytes")
}

/// The typed outcome of a rejected replay, as the vector files spell it.
fn outcome(error: &ReplayError) -> String {
    match error {
        ReplayError::CidMismatch { .. } => "CidMismatch".into(),
        ReplayError::Decode(Dasl::Malformed { message }) => format!("Malformed: {message}"),
        ReplayError::Decode(Dasl::Float) => "Float".into(),
        ReplayError::Decode(Dasl::TooDeep) => "TooDeep".into(),
        ReplayError::Decode(Dasl::Cid { source }) => format!("Cid: {source}"),
        other => format!("unexpected: {other}"),
    }
}

/// The profile file: Lean-emitted depth-boundary vectors and the out-of-profile records.
fn profile() -> Json {
    let doc = data("depth.json");
    assert_eq!(doc["maxDepth"].as_u64(), Some(PROFILE_MAX_DEPTH as u64));
    assert_eq!(PROFILE_MAX_DEPTH, MAX_DEPTH);
    doc
}

fn depth(vector: &Json) -> usize {
    vector["depth"].as_u64().expect("depth") as usize
}

/// Every Hydrogen record is identified by the raw CID of its bytes. Records within the bounded
/// profile replay and get Silmaril's Lexicon verdict; deeper ones must be listed in
/// `depth.json` as required `TooDeep` negatives, and every listed one must occur.
#[test]
fn hydrogen_vectors_replay_and_match_silmaril_lexicon_verdicts() {
    let lexicons = Path::new(env!("CARGO_MANIFEST_DIR")).join("lexicons/inc/compsci/covalence");
    let catalogue = Catalogue::load(&lexicons).expect("catalogue");
    let doc = data("hydrogen.json");
    let profile = profile();
    let required = profile["outOfProfile"].as_array().expect("outOfProfile");
    let (mut positive, mut schema_negative, mut too_deep) = (0, 0, Vec::new());
    for vector in vectors(&doc) {
        let name = field(vector, "name");
        let bytes = bytes(vector);
        assert_eq!(raw_cid(&bytes).to_string(), field(vector, "cid"), "{name}");
        let nesting = nesting_depth(&bytes).unwrap_or_else(|| panic!("{name}: not one CBOR item"));
        let result = replay_block(&bytes, field(vector, "cid"));
        if nesting > PROFILE_MAX_DEPTH {
            let listed = required
                .iter()
                .find(|record| field(record, "name") == name)
                .unwrap_or_else(|| panic!("{name}: {nesting} deep but not a listed negative"));
            assert_eq!(field(listed, "cid"), field(vector, "cid"), "{name}");
            assert_eq!(depth(listed), nesting, "{name}");
            assert_eq!(
                outcome(&result.expect_err(name)),
                field(listed, "expect"),
                "{name}"
            );
            too_deep.push(name);
            continue;
        }
        let value = result.unwrap_or_else(|error| panic!("{name}: {error}"));
        let verdict = catalogue.validate(field(vector, "ref"), &value);
        let silmaril = vector["lexiconValid"].as_bool().expect("lexiconValid");
        assert_eq!(verdict.is_ok(), silmaril, "{name}: {verdict:?}");
        assert_eq!(
            silmaril,
            vector["silmarilReads"].as_bool().expect("silmarilReads"),
            "{name}"
        );
        if silmaril {
            positive += 1;
        } else {
            schema_negative += 1;
        }
    }
    let listed: Vec<&str> = required
        .iter()
        .map(|record| field(record, "name"))
        .collect();
    assert_eq!(too_deep, listed, "required TooDeep negatives");
    assert_eq!((positive, schema_negative, too_deep.len()), (19, 5, 1));
}

/// `ObjectCodecTest.deep` (603 nested containers) is out of the bounded profile: a required
/// negative whose bytes still hash to the recorded CID and whose decoding returns `TooDeep`.
#[test]
fn deep_hydrogen_record_is_a_required_too_deep_negative() {
    let doc = data("hydrogen.json");
    let profile = profile();
    let listed = &profile["outOfProfile"][0];
    assert_eq!(field(listed, "name"), "ObjectCodecTest.deep");
    assert_eq!((depth(listed), field(listed, "expect")), (603, "TooDeep"));
    let vector = vectors(&doc)
        .iter()
        .find(|vector| field(vector, "name") == "ObjectCodecTest.deep")
        .expect("ObjectCodecTest.deep is required in hydrogen.json");
    let bytes = bytes(vector);
    assert_eq!(listed["size"].as_u64(), Some(bytes.len() as u64));
    assert_eq!(field(vector, "cid"), field(listed, "cid"));
    assert_eq!(raw_cid(&bytes).to_string(), field(listed, "cid"));
    assert_eq!(nesting_depth(&bytes), Some(603));
    let error = replay_block(&bytes, field(listed, "cid")).expect_err("603 deep must not decode");
    assert_eq!(outcome(&error), "TooDeep");
    assert!(matches!(Value::decode(&bytes), Err(Dasl::TooDeep)));
}

/// `[[…[0]…]]` or `{"": … {} …}` with `depth` containers, built in Rust.
fn nested(shape: &str, depth: usize) -> Value {
    let mut value = match shape {
        "lists" => Value::Integer(0),
        "maps" => Value::Map(BTreeMap::new()),
        other => panic!("shape {other}"),
    };
    for _ in usize::from(shape == "maps")..depth {
        value = match shape {
            "lists" => Value::List(vec![value]),
            _ => Value::Map(BTreeMap::from([(String::new(), value)])),
        };
    }
    value
}

/// Lean-written blocks 126 and 127 containers deep: Rust decodes and encodes 126 (byte-identical,
/// same CID) and rejects 127 on both decode and encode with `TooDeep`.
#[test]
fn lean_depth_boundary_vectors_accept_126_and_reject_127() {
    let profile = profile();
    let mut seen = Vec::new();
    for vector in profile["boundary"].as_array().expect("boundary") {
        let name = field(vector, "name");
        let (shape, depth) = (field(vector, "shape"), depth(vector));
        let bytes = bytes(vector);
        assert_eq!(raw_cid(&bytes).to_string(), field(vector, "cid"), "{name}");
        assert_eq!(nesting_depth(&bytes), Some(depth), "{name}");
        let built = nested(shape, depth);
        let expect = field(vector, "expect");
        assert_eq!(expect == "ok", depth <= PROFILE_MAX_DEPTH, "{name}");
        match replay_block(&bytes, field(vector, "cid")) {
            Ok(value) => {
                assert_eq!(expect, "ok", "{name}");
                assert_eq!(value, built, "{name}");
                assert_eq!(built.encode().expect(name), bytes, "{name}");
            }
            Err(error) => {
                assert_eq!(outcome(&error), expect, "{name}");
                assert!(matches!(built.encode(), Err(Dasl::TooDeep)), "{name}");
            }
        }
        seen.push((shape.to_owned(), depth));
    }
    seen.sort();
    let want: Vec<(String, usize)> = ["lists", "maps"]
        .into_iter()
        .flat_map(|shape| [126, 127].map(|depth| (shape.to_owned(), depth)))
        .collect();
    assert_eq!(seen, want);
}

#[test]
fn silmaril_schema_negatives_fail_for_the_stated_reason() {
    let lexicons = Path::new(env!("CARGO_MANIFEST_DIR")).join("lexicons/inc/compsci/covalence");
    let catalogue = Catalogue::load(&lexicons).expect("catalogue");
    let doc = data("hydrogen.json");
    let reason = |name: &str| {
        let vector = vectors(&doc)
            .iter()
            .find(|vector| field(vector, "name") == name)
            .expect(name);
        let value = replay(&bytes(vector), field(vector, "cid")).expect(name);
        catalogue
            .validate(field(vector, "ref"), &value)
            .expect_err(name)
    };
    let undeclared = |field: &str| Invalid::Undeclared {
        path: String::new(),
        field: field.into(),
    };
    assert_eq!(reason("ObjectCodecTest.withStratum"), undeclared("stratum"));
    assert_eq!(reason("LexiconsTest.unknownKey"), undeclared("stratum"));
    let missing = Invalid::Missing {
        path: String::new(),
        field: "conclusion".into(),
    };
    assert_eq!(reason("LexiconsTest.missingField"), missing);
    let type_name = Invalid::TypeName {
        path: String::new(),
        expected: "inc.compsci.covalence.judgment".into(),
    };
    assert_eq!(reason("LexiconsTest.wrongType"), type_name);
    let kind = Invalid::Kind {
        path: "/meta/labels".into(),
        expected: "array",
    };
    assert_eq!(reason("LexiconsTest.badLabels"), kind);
}

#[test]
fn derived_negative_vectors_are_rejected_with_typed_errors() {
    let doc = data("negative.json");
    for vector in vectors(&doc) {
        let name = field(vector, "name");
        let error = replay(&bytes(vector), field(vector, "cid")).expect_err(name);
        assert_eq!(outcome(&error), field(vector, "expect"), "{name}");
    }
}

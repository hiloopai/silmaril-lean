//! Record round trips, strict decoding, and signatures.

use std::collections::BTreeMap;

use covalence_lib_cid::{Codec, HashFn};
use covalence_lib_dasl::Value;

use super::fixture::{Wiki, round_trip};
use crate::*;

fn map_of<R: Record>(record: &R) -> BTreeMap<String, Value> {
    let Value::Map(map) = record.to_value().unwrap() else {
        unreachable!()
    };
    map
}

fn decode<R: Record>(map: BTreeMap<String, Value>) -> Result<R, DecodeError> {
    R::decode(&Value::Map(map).encode().unwrap())
}

fn schema<R: Record>(map: BTreeMap<String, Value>) -> SchemaError {
    match decode::<R>(map) {
        Err(DecodeError::Schema(error)) => error,
        other => panic!("expected a schema error, got {other:?}"),
    }
}

#[test]
fn every_record_round_trips() {
    let w = Wiki::new();
    round_trip(&w.store.get::<LogicV1>(&w.logic).unwrap());
    round_trip(&w.store.get::<TheoryV1>(&w.order).unwrap());
    round_trip(&w.store.get::<ClaimV1>(&w.c3).unwrap());
    round_trip(&w.store.get::<WitnessV1>(&w.w3a).unwrap());
    round_trip(w.epoch.state());
    round_trip(w.epoch.corpus());
    round_trip(w.epoch.checker());
    let mut k4 = w.k4();
    k4.report.axioms_used.insert("propext".into());
    round_trip(&k4);
    let mut rejected = w.k3a();
    rejected.outcome = Outcome::Rejected;
    rejected.report.error = Some("type mismatch".into());
    round_trip(&rejected);
    round_trip(&test_issuer::record());
    round_trip(&sign_judgment(&w.key, w.issuer, k4.cid().unwrap(), w.order).unwrap());
    round_trip(&w.policy);
    let upgrade = UpgradeV1 {
        before: w.epoch.manifest(),
        after: w.epoch.manifest(),
    };
    round_trip(&upgrade);
    let certificate = CertificateV1 {
        upgrade: upgrade.cid().unwrap(),
        verdicts: BTreeMap::from([(w.w3a, Outcome::Accepted), (w.wbad, Outcome::Rejected)]),
    };
    round_trip(&certificate);
    for outcome in [Outcome::Accepted, Outcome::Rejected] {
        round_trip(
            &sign_transition(
                &w.key,
                TransitionV1 {
                    issuer: w.issuer,
                    policy: w.policy_link,
                    generation: 3,
                    before: w.epoch.manifest(),
                    after: w.epoch.manifest(),
                    upgrade: upgrade.cid().unwrap(),
                    certificate: certificate.cid().unwrap(),
                    corpus: w.epoch.state().corpus,
                    successor_policy: w.policy_link,
                    outcome,
                    signature: [0; 64],
                },
            )
            .unwrap(),
        );
    }
    let receipt = w.store.get::<ImportReceiptV1>(&w.receipt).unwrap();
    round_trip(&receipt);
    let mut aliases = w.store.get::<AliasesV1>(&receipt.aliases).unwrap();
    round_trip(&aliases);
    for info in [
        BinderInfo::Implicit,
        BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit,
    ] {
        let alias = aliases.entries.values_mut().next().unwrap();
        alias.binders.insert(
            7,
            Binder {
                name: String::new(),
                info,
            },
        );
        round_trip(&aliases);
    }
    let mut context = w.v2();
    let admitted = admit(&w.policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap();
    context.record(admitted).unwrap();
    let mut snapshot = context.snapshot(w.receipt, w.policy_link, None).unwrap();
    round_trip(&snapshot);
    snapshot.previous = Some(w.receipt);
    round_trip(&snapshot);
}

#[test]
fn closed_fields_and_exact_types() {
    let w = Wiki::new();
    let claim = w.store.get::<ClaimV1>(&w.c3).unwrap();
    let mut map = map_of(&claim);
    map.insert("extra".into(), Value::Integer(1));
    assert!(
        matches!(schema::<ClaimV1>(map), SchemaError::Unknown { field, .. } if field == "extra")
    );
    let mut map = map_of(&claim);
    map.remove("sentence");
    assert!(
        matches!(schema::<ClaimV1>(map), SchemaError::Missing { field, .. } if field == "sentence")
    );
    let mut map = map_of(&claim);
    map.insert("$type".into(), Value::String(WitnessV1::TYPE.into()));
    assert!(matches!(
        schema::<ClaimV1>(map),
        SchemaError::WrongType { .. }
    ));
    let mut map = map_of(&claim);
    map.remove("$type");
    assert!(matches!(
        schema::<ClaimV1>(map),
        SchemaError::WrongType { actual: None, .. }
    ));
    // Optional fields are omitted, never null.
    let mut snapshot = map_of(&w.v2().snapshot(w.receipt, w.policy_link, None).unwrap());
    snapshot.insert("previous".into(), Value::Null);
    assert!(matches!(
        schema::<SnapshotV1>(snapshot),
        SchemaError::Null { .. }
    ));
}

#[test]
fn links_must_be_profile_links() {
    let w = Wiki::new();
    let claim = w.store.get::<ClaimV1>(&w.c3).unwrap();
    let mut map = map_of(&claim);
    map.insert("logic".into(), Value::String(w.logic.to_string()));
    assert!(matches!(schema::<ClaimV1>(map), SchemaError::Shape { .. }));
    let mut map = map_of(&claim);
    map.insert("logic".into(), Value::Link(raw_link(b"x")));
    assert!(matches!(
        schema::<ClaimV1>(map),
        SchemaError::LinkFormat {
            expected: LinkKind::Record,
            ..
        }
    ));
    let mut map = map_of(&claim);
    map.insert(
        "logic".into(),
        Value::Link(Link::of(Codec::Drisl, HashFn::Sha256, b"x")),
    );
    assert!(matches!(
        schema::<ClaimV1>(map),
        SchemaError::LinkFormat { .. }
    ));
    // A raw field holding a record link, and encode refusing what decode would.
    let mut checker = w.epoch.checker().clone();
    checker.code = w.logic;
    assert!(matches!(
        checker.encode(),
        Err(SchemaError::LinkFormat {
            expected: LinkKind::Raw,
            ..
        })
    ));
}

#[test]
fn sets_are_strictly_ascending() {
    let w = Wiki::new();
    let theory = w.store.get::<TheoryV1>(&w.order).unwrap();
    let decls: Vec<Value> = theory.decls.iter().map(|link| Value::Link(*link)).collect();
    let mut map = map_of(&theory);
    map.insert(
        "decls".into(),
        Value::List(decls.iter().rev().cloned().collect()),
    );
    assert!(matches!(
        schema::<TheoryV1>(map),
        SchemaError::Unsorted { .. }
    ));
    let mut map = map_of(&theory);
    map.insert(
        "decls".into(),
        Value::List(vec![decls[0].clone(), decls[0].clone()]),
    );
    assert!(matches!(
        schema::<TheoryV1>(map),
        SchemaError::Unsorted { .. }
    ));
    let mut map = map_of(&w.policy);
    map.insert(
        "permittedAxioms".into(),
        Value::List(vec![Value::String("b".into()), Value::String("a".into())]),
    );
    assert!(matches!(
        schema::<PolicyV1>(map),
        SchemaError::Unsorted { .. }
    ));
    let certificate = CertificateV1 {
        upgrade: w.logic,
        verdicts: BTreeMap::from([(w.w3a, Outcome::Accepted)]),
    };
    let mut map = map_of(&certificate);
    let Value::List(entries) = &map["verdicts"] else {
        unreachable!()
    };
    let Value::Map(entry) = &entries[0] else {
        unreachable!()
    };
    let mut other = entry.clone();
    other.insert("outcome".into(), Value::String("rejected".into()));
    map.insert(
        "verdicts".into(),
        Value::List(vec![Value::Map(entry.clone()), Value::Map(other)]),
    );
    assert!(matches!(
        schema::<CertificateV1>(map),
        SchemaError::Unsorted { .. }
    ));
}

#[test]
fn field_rules() {
    let w = Wiki::new();
    let mut issuer = map_of(&test_issuer::record());
    issuer.insert("publicKey".into(), Value::Bytes(vec![0; 31].into()));
    assert!(matches!(
        schema::<IssuerV1>(issuer),
        SchemaError::Invalid { .. }
    ));
    let judgment = sign_judgment(&w.key, w.issuer, w.c3, w.order).unwrap();
    let mut map = map_of(&judgment);
    map.insert("signature".into(), Value::Bytes(vec![0; 63].into()));
    assert!(matches!(
        schema::<JudgmentV1>(map),
        SchemaError::Invalid { .. }
    ));
    let mut state = map_of(w.epoch.state());
    state.insert("version".into(), Value::Integer(-1));
    assert!(matches!(
        schema::<StateV1>(state),
        SchemaError::Invalid { .. }
    ));
    let mut accepted = w.k3a();
    accepted.report.error = Some("but accepted".into());
    assert!(matches!(
        accepted.encode(),
        Err(SchemaError::Invalid { .. })
    ));
    let mut huge = w.epoch.state().clone();
    huge.version = u64::MAX;
    assert!(matches!(huge.encode(), Err(SchemaError::Invalid { .. })));
    // An admitted entry must be listed in the snapshot's sets.
    let mut context = w.v2();
    let admitted = admit(&w.policy, &w.evidence(w.judge(&w.k3a())), &context).unwrap();
    context.record(admitted).unwrap();
    let mut snapshot = context.snapshot(w.receipt, w.policy_link, None).unwrap();
    snapshot.checks.clear();
    assert!(matches!(
        snapshot.encode(),
        Err(SchemaError::Invalid { .. })
    ));
    // Commit OIDs are the object format's lowercase hex.
    let mut receipt = w.store.get::<ImportReceiptV1>(&w.receipt).unwrap();
    receipt.source.commit = receipt.source.commit.to_uppercase();
    assert!(receipt.encode().is_err());
    receipt.source.commit = "ab".repeat(20);
    receipt.source.object_format = ObjectFormat::Sha256;
    assert!(receipt.encode().is_err());
    // Alias rules.
    let mut aliases = AliasesV1::default();
    aliases.entries.insert(
        vec!["x".into()],
        Alias {
            witness: Some(w.w3a),
            proof_binders: Some(BTreeMap::new()),
            ..Alias::default()
        },
    );
    assert!(aliases.encode().is_err(), "a witness without its claim");
    aliases.entries.insert(
        vec!["x".into()],
        Alias {
            claim: Some(w.c3),
            proof_binders: Some(BTreeMap::new()),
            ..Alias::default()
        },
    );
    assert!(aliases.encode().is_err(), "proofBinders without witness");
    aliases.entries.insert(
        vec!["x".into()],
        Alias {
            decl: Some(w.d3),
            binders: BTreeMap::from([(
                0,
                Binder {
                    name: "a".into(),
                    info: BinderInfo::Default,
                },
            )]),
            ..Alias::default()
        },
    );
    assert!(aliases.encode().is_err(), "rows are one-based");
}

#[test]
fn drisl_must_be_canonical() {
    let w = Wiki::new();
    let bytes = w.store.get::<ClaimV1>(&w.c3).unwrap().encode().unwrap();
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        ClaimV1::decode(&trailing),
        Err(DecodeError::Drisl(_))
    ));
    // 1 with a one-byte head, a float, and {"b", "a"} / {"aa", "b"} key orders.
    for bytes in [
        &[0x18, 0x01][..],
        &[0xfb, 0, 0, 0, 0, 0, 0, 0, 0],
        &[0xa2, 0x61, b'b', 0x01, 0x61, b'a', 0x02],
        &[0xa2, 0x62, b'a', b'a', 0x01, 0x61, b'b', 0x02],
    ] {
        assert!(
            matches!(decode_canonical(bytes), Err(DecodeError::Drisl(_))),
            "{bytes:02x?}"
        );
    }
    assert!(decode_canonical(&[0xa2, 0x61, b'b', 0x01, 0x62, b'a', b'a', 0x02]).is_ok());
}

#[test]
fn arena_headers_and_lemma_sentences() {
    let w = Wiki::new();
    let (value, view) = w.store.get_arena(&w.d3, Expect::DeclArena).unwrap();
    assert_eq!(view.imports, vec![w.alpha, w.le]);
    let header = view.decl.unwrap();
    assert_eq!(
        (header.kind, header.name.last().unwrap().as_str()),
        (DeclKind::Theorem, "le_trans3")
    );
    // Stripping `decl` from a theorem gives its sentence; axioms have no sentence.
    assert_eq!(theorem_sentence(&value).unwrap(), w.s3);
    let (axiom, _) = w.store.get_arena(&w.le, Expect::DeclArena).unwrap();
    assert!(theorem_sentence(&axiom).is_err());
    let Value::Map(mut map) = value else {
        unreachable!()
    };
    map.insert("extra".into(), Value::Null);
    assert!(ArenaView::from_value(&Value::Map(map)).is_err());
}

#[test]
fn signatures_verify_and_detect_tampering() {
    let w = Wiki::new();
    let issuer = test_issuer::record();
    let judgment = sign_judgment(&w.key, w.issuer, w.c3, w.order).unwrap();
    verify_judgment(&issuer, &judgment).unwrap();
    assert_eq!(
        judgment,
        sign_judgment(&w.key, w.issuer, w.c3, w.order).unwrap(),
        "deterministic"
    );
    let mut flipped = judgment.clone();
    flipped.signature[0] ^= 1;
    assert!(matches!(
        verify_judgment(&issuer, &flipped),
        Err(SignatureError::Invalid(_))
    ));
    let mut moved = judgment.clone();
    moved.context = w.rel2;
    assert!(matches!(
        verify_judgment(&issuer, &moved),
        Err(SignatureError::Invalid(_))
    ));
    let other = issuer_record("other", &SigningKey::from_bytes(&[7; 32]).verifying_key());
    assert!(matches!(
        verify_judgment(&other, &judgment),
        Err(SignatureError::IssuerMismatch { .. })
    ));
    // A public key that is not a curve point.
    let bad = (0..=255u8)
        .map(|byte| IssuerV1 {
            name: "bad".into(),
            public_key: [byte; 32],
        })
        .find(|issuer| VerifyingKey::from_bytes(&issuer.public_key).is_err())
        .unwrap();
    // Transition decisions verify the same way, and a judgment's signature is not one.
    let transition = sign_transition(
        &w.key,
        TransitionV1 {
            issuer: w.issuer,
            policy: w.policy_link,
            generation: 0,
            before: w.epoch.manifest(),
            after: w.epoch.manifest(),
            upgrade: w.c3,
            certificate: w.c3,
            corpus: w.epoch.state().corpus,
            successor_policy: w.policy_link,
            outcome: Outcome::Accepted,
            signature: judgment.signature,
        },
    )
    .unwrap();
    verify_transition(&issuer, &transition).unwrap();
    let mut replayed = transition.clone();
    replayed.signature = judgment.signature;
    assert!(matches!(
        verify_transition(&issuer, &replayed),
        Err(SignatureError::Invalid(_))
    ));
    let mut declined = transition;
    declined.outcome = Outcome::Rejected;
    assert!(matches!(
        verify_transition(&issuer, &declined),
        Err(SignatureError::Invalid(_))
    ));
    let forged = JudgmentV1 {
        issuer: bad.cid().unwrap(),
        ..judgment
    };
    assert!(matches!(
        verify_judgment(&bad, &forged),
        Err(SignatureError::PublicKey(_))
    ));
}

/// Regression vectors for other implementations (the browser verifier), produced by this crate
/// (ed25519-dalek 2.2.0, covalence-lib-dasl at the pinned revision); not cross-checked against an
/// independent implementation.
#[test]
fn pinned_vectors() {
    let key = test_issuer::signing_key();
    let hex = |bytes: &[u8]| {
        bytes
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    let state = StateV1 {
        version: 1,
        corpus: record_link(b"corpus"),
    };
    let judgment = sign_judgment(
        &key,
        record_link(b"issuer"),
        record_link(b"check"),
        record_link(b"theory"),
    )
    .unwrap();
    let actual = (
        hex(key.verifying_key().as_bytes()),
        state.cid().unwrap().to_string(),
        hex(&judgment.signature),
    );
    assert_eq!(
        (actual.0.as_str(), actual.1.as_str(), actual.2.as_str()),
        (PINNED_PUBLIC_KEY, PINNED_STATE_CID, PINNED_SIGNATURE)
    );
}

const PINNED_PUBLIC_KEY: &str = "bb0256e8693db73f9b54feecde2c60b0192d1c6265d5ab4be76a870890a03cd7";
const PINNED_STATE_CID: &str = "bafyr4igwv3as27nns26m2ybqxdnz5qvlagep6vv62ucrv4c2sjtbj5fm4a";
const PINNED_SIGNATURE: &str = "a6203eef02b043fd0e8be03e34e7aa816070c237083faada9f001a3b639de3f897bfef8862a9f31c7b0706e3c1ccea8f45a98352369129684719ed268ff7b604";

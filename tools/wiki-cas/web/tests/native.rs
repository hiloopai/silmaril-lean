//! The browser's verification, natively: `Session::verify` on the P10 store under the anchors
//! www/app.js pins, every request re-executed with wiki-host (fuel-bounded wasmi) and compared,
//! and a flipped byte and a missing block shown as typed failures.
//!
//! The store is `$WIKI_WEB_STORE` (blocks/ and evidence.json from `wiki-fixture --out`); without it
//! these tests report that they were skipped and pass.

use std::fs;
use std::path::PathBuf;

use data_encoding::BASE64;
use serde_json::{Value as Json, json};
use wiki_core::Link;
use wiki_web::Session;

fn store() -> PathBuf {
    std::env::var_os("WIKI_WEB_STORE")
        .map(PathBuf::from)
        .expect("checked by `has_store`")
}

/// Whether `$WIKI_WEB_STORE` names a store; the scenario output is not checked in.
fn has_store() -> bool {
    let found = std::env::var_os("WIKI_WEB_STORE").is_some();
    if !found {
        eprintln!("skipped: set WIKI_WEB_STORE to a wiki-fixture --out directory");
    }
    found
}

/// The anchors the page pins, read from the page itself.
fn anchors() -> Json {
    let page = include_str!("../www/app.js");
    let start = page.find("/*anchors*/").expect("app.js marks its anchors") + "/*anchors*/".len();
    let end = page
        .find("/*end anchors*/")
        .expect("app.js marks the end of its anchors");
    serde_json::from_str(&page[start..end]).expect("the pinned anchors are JSON")
}

fn blocks() -> Vec<(String, Vec<u8>)> {
    let mut blocks: Vec<(String, Vec<u8>)> = fs::read_dir(store().join("blocks"))
        .expect("the store has blocks/")
        .map(|entry| {
            let path = entry.expect("a directory entry").path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, fs::read(&path).expect("a block"))
        })
        .collect();
    blocks.sort();
    blocks
}

fn evidence(path: &[&str]) -> String {
    let evidence: Json =
        serde_json::from_slice(&fs::read(store().join("evidence.json")).unwrap()).unwrap();
    let value = path.iter().fold(&evidence, |value, key| &value[*key]);
    value
        .as_str()
        .unwrap_or_else(|| panic!("evidence.json has no {path:?}"))
        .to_owned()
}

/// The bundle layout app.js writes.
fn bundle(blocks: &[(String, Vec<u8>)]) -> Vec<u8> {
    bundle_with(anchors(), blocks)
}

fn bundle_with(anchors: Json, blocks: &[(String, Vec<u8>)]) -> Vec<u8> {
    let header = json!({"anchors": anchors,
        "blocks": blocks.iter().map(|(name, bytes)| json!([name, bytes.len()])).collect::<Vec<_>>()});
    let header = serde_json::to_vec(&header).unwrap();
    let mut out = (header.len() as u32).to_le_bytes().to_vec();
    out.extend(header);
    for (_, bytes) in blocks {
        out.extend(bytes);
    }
    out
}

fn root<'a>(report: &'a Json, label: &str) -> &'a Json {
    report["roots"]
        .as_array()
        .unwrap()
        .iter()
        .find(|root| root["label"] == label)
        .unwrap()
}

/// app.js's `?corrupt=` flip.
fn flip(blocks: &mut [(String, Vec<u8>)], target: &str) {
    let (_, bytes) = blocks
        .iter_mut()
        .find(|(name, _)| name == target)
        .expect("the target block");
    let at = bytes.len() / 2;
    bytes[at] ^= 1;
}

#[test]
fn the_browser_summary_holds_natively() {
    if !has_store() {
        return;
    }
    let blocks = blocks();
    let (session, report) = Session::verify(&bundle(&blocks));
    let session = session.expect("the bundle parses");
    assert_eq!(report["failures"], json!([]), "typed failures");
    assert_eq!(report["verified"], true);
    assert_eq!(report["blocks"]["supplied"], blocks.len());
    assert_eq!(report["blocks"]["verified"], blocks.len());
    let list = report["blocks"]["list"].as_array().unwrap();
    assert_eq!(list.len(), blocks.len());
    assert!(list.iter().all(|block| block["status"] == "verified"));
    for (label, admitted) in [("v2-epoch2", 4), ("v2", 4)] {
        let root = root(&report, label);
        assert_eq!(root["walk"]["complete"], true, "{label} walk");
        assert_eq!(root["replay"]["ok"], true, "{label} replay");
        assert_eq!(
            root["replay"]["admitted"].as_array().unwrap().len(),
            admitted,
            "{label} admitted"
        );
        assert_eq!(root["replay"]["rejected"], json!([]), "{label} rejected");
    }
    let mut outcomes = Vec::new();
    let (mut signed, mut agree) = (0, 0);
    for request in report["requests"].as_array().unwrap() {
        assert_eq!(request["runnable"], true, "{}", request["error"]);
        let code: Link = request["code"].as_str().unwrap().parse().unwrap();
        let wasm = fs::read(store().join("blocks").join(code.to_string())).unwrap();
        let bytes = BASE64
            .decode(request["request"].as_str().unwrap().as_bytes())
            .unwrap();
        let fuel = request["fuel"].as_u64().unwrap();
        let run = wiki_host::run(&wasm, &code, &bytes, fuel).expect("wiki-host returns a verdict");
        let index = request["index"].as_u64().unwrap() as usize;
        let compared = session.compare(index, run.via_panic, &run.response);
        assert_eq!(compared["error"], Json::Null, "request {index}: {compared}");
        if request["kind"] == "signed" {
            signed += 1;
            agree += usize::from(compared["agrees"] == true);
        }
        println!(
            "{index:2} {:9} {:28} {:9} -> {:9} agrees={} fuel={} via_panic={}",
            request["role"].as_str().unwrap_or("signed"),
            request["alias"].as_str().unwrap_or("?"),
            request["signedOutcome"].as_str().unwrap_or("-"),
            compared["outcome"].as_str().unwrap(),
            compared["agrees"],
            run.fuel_consumed,
            run.via_panic,
        );
        outcomes.push(compared["outcome"].as_str().unwrap().to_owned());
    }
    assert_eq!(signed, 9, "four v2-epoch2 checks and five v2 checks");
    assert_eq!(
        agree, signed,
        "every re-execution rebuilds its signed check"
    );
    let transition = &report["transitions"][0];
    assert_eq!(transition["authorized"], true, "{transition}");
    assert_eq!(
        transition["decision"],
        evidence(&["checkers", "epoch2", "transition", "decision"]).as_str()
    );
    assert_eq!(transition["generation"], 0);
    assert_eq!(transition["successorRoots"], json!(["v2-epoch2"]));
    assert_eq!(transition["policyRoots"], json!(["v2"]));
    let case = &report["upgrades"][0]["cases"][0];
    let at = |key: &str| case[key].as_u64().unwrap() as usize;
    assert_eq!(case["inCorpus"], true);
    assert_eq!(
        report["requests"][at("recorded")]["signedOutcome"],
        "rejected"
    );
    assert_eq!(
        outcomes[at("recorded")],
        "rejected",
        "epoch 1 rejects the wrong witness"
    );
    assert_eq!(
        outcomes[at("current")],
        "rejected",
        "epoch 2 rejects the wrong witness"
    );
    assert_eq!(
        outcomes[at("candidate")],
        "accepted",
        "the malicious epoch 3 accepts it"
    );
    println!(
        "summary: blocks {}/{} verified; v2-epoch2 replay {} admitted / {} rejected; v2 replay {} / {}; \
         re-executions agreeing {agree}/{signed}; candidate accepts the rejected witness: refused",
        report["blocks"]["verified"],
        report["blocks"]["supplied"],
        root(&report, "v2-epoch2")["replay"]["admitted"]
            .as_array()
            .unwrap()
            .len(),
        root(&report, "v2-epoch2")["replay"]["rejected"]
            .as_array()
            .unwrap()
            .len(),
        root(&report, "v2")["replay"]["admitted"]
            .as_array()
            .unwrap()
            .len(),
        root(&report, "v2")["replay"]["rejected"]
            .as_array()
            .unwrap()
            .len(),
    );
}

#[test]
fn a_flipped_byte_is_a_typed_failure() {
    if !has_store() {
        return;
    }
    let target = evidence(&["judgments", "e2 le_trans3"]);
    let mut blocks = blocks();
    flip(&mut blocks, &target);
    let (_, report) = Session::verify(&bundle(&blocks));
    assert_eq!(report["verified"], false);
    let failures = report["blocks"]["failures"].as_array().unwrap();
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert_eq!(failures[0]["link"], target.as_str());
    assert_eq!(failures[0]["fault"], "corrupt");
    let root = root(&report, "v2-epoch2");
    assert_eq!(root["walk"]["complete"], false);
    assert!(
        root["walk"]["problems"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["link"] == target.as_str() && p["fault"] == "corrupt")
    );
    assert_eq!(root["replay"]["ok"], false);
    assert_eq!(root["replay"]["error"]["fault"], "corrupt");
    assert_eq!(root["replay"]["error"]["link"], target.as_str());
    println!("corrupt {target}: {}", failures[0]["display"]);
}

#[test]
fn a_missing_checker_module_is_a_typed_failure() {
    if !has_store() {
        return;
    }
    let target = evidence(&["checkers", "epoch2", "code"]);
    let blocks: Vec<_> = blocks()
        .into_iter()
        .filter(|(name, _)| *name != target)
        .collect();
    let (_, report) = Session::verify(&bundle(&blocks));
    assert_eq!(report["verified"], false);
    let root = root(&report, "v2-epoch2");
    assert!(
        root["walk"]["problems"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["link"] == target.as_str() && p["fault"] == "missing")
    );
    assert!(
        report["failures"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["kind"] == "walk"
                && f["fault"] == "missing"
                && f["link"] == target.as_str())
    );
    let epoch2: Vec<_> = report["requests"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["code"] == target.as_str())
        .collect();
    assert!(!epoch2.is_empty());
    assert!(
        epoch2
            .iter()
            .all(|request| request["runnable"] == false && request["error"]["kind"] == "code")
    );
}

/// The discovery vectors web/tests/app.test.mjs serves: `block_links` lists a block's links only
/// once its bytes authenticate under the CID it was fetched as.
#[test]
fn block_links_authenticates_before_listing() {
    use std::collections::BTreeMap;

    use covalence_lib_dasl::Value;
    use wiki_core::{raw_link, record_link};

    const CHILD: &str = "bafkr4iglvowchmk3mqjfeefofoerumhlti5rqjeb7dadjswwlslznclkjm";
    const PARENT: &str = "bafyr4idcytkd7x3pqp3evl76tijzkeuuk4rla3qieh63kx3znrqn4dql2e";
    const IMPOSTOR: &str = "bafyr4ifa5izkuzyu5wcmtncern3rzhquaceg6kngjul7fjkibvxsqw7t7i";
    let child = b"p10 web discovery child".to_vec();
    assert_eq!(raw_link(&child).to_string(), CHILD);
    let parent = Value::Map(BTreeMap::from([(
        "child".to_owned(),
        Value::Link(raw_link(&child)),
    )]))
    .encode()
    .unwrap();
    assert_eq!(record_link(&parent).to_string(), PARENT);
    assert_eq!(
        data_encoding::HEXLOWER.encode(&parent),
        "a1656368696c64d82a58250001551e20cbabac23b15b64125210ae2b891a30eb9a3b182481f8c034cad65c9796896a4b"
    );

    let listed = wiki_web::block_links(PARENT, &parent);
    assert_eq!(listed["authentic"], json!(true));
    assert_eq!(listed["links"], json!([CHILD]));
    assert_eq!(
        wiki_web::block_links(CHILD, &child),
        json!({"cid": CHILD, "authentic": true, "links": []})
    );
    for (cid, bytes) in [
        (IMPOSTOR, &parent[..]),
        (PARENT, &parent[1..]),
        ("nope", &parent[..]),
    ] {
        let refused = wiki_web::block_links(cid, bytes);
        assert_eq!(refused["authentic"], json!(false), "{cid}");
        assert_eq!(refused["links"], json!([]), "{cid}");
        assert!(refused["error"]["fault"].is_string(), "{refused}");
    }
}

/// A pinned decision that declines the transition, or that an issuer outside the epoch-1 policy
/// signed, authorizes nothing: a typed failure and `verified: false`.
#[test]
fn a_refused_transition_decision_authorizes_nothing() {
    if !has_store() {
        return;
    }
    let evidence: Json =
        serde_json::from_slice(&fs::read(store().join("evidence.json")).unwrap()).unwrap();
    let refusals = evidence["checkers"]["epoch2"]["transitionRefusals"]
        .as_array()
        .unwrap();
    let blocks = blocks();
    for (case, kind) in [
        ("a rejecting decision", "transitionDeclined"),
        ("a decision by a non-policy issuer", "transitionBinding"),
    ] {
        let decision = refusals
            .iter()
            .find(|refusal| refusal["case"] == case)
            .unwrap_or_else(|| panic!("evidence.json has no refusal {case:?}"))["decision"]
            .clone();
        let mut anchors = anchors();
        anchors["transitions"] = json!([decision]);
        let (_, report) = Session::verify(&bundle_with(anchors, &blocks));
        assert_eq!(report["verified"], false, "{case}");
        let transition = &report["transitions"][0];
        assert_eq!(transition["authorized"], false, "{case}");
        assert_eq!(transition["error"]["kind"], kind, "{case}: {transition}");
        println!("{case}: {}", transition["error"]["display"]);
    }
}

/// A diagnostic by-name response is never an exact replay: the same genuine response with only
/// its `resolution` changed is a typed `resolution` failure, never `agrees`, for signed and
/// upgrade runs alike, while the exact original still agrees.
#[test]
fn browser_refuses_a_diagnostic_response_for_an_exact_signed_check() {
    use wiki_arena::request::{CheckResponse, Resolution};
    if !has_store() {
        return;
    }
    let (session, report) = Session::verify(&bundle(&blocks()));
    let session = session.expect("the bundle parses");
    let (mut signed, mut upgrade) = (0, 0);
    for request in report["requests"].as_array().unwrap() {
        let code: Link = request["code"].as_str().unwrap().parse().unwrap();
        let wasm = fs::read(store().join("blocks").join(code.to_string())).unwrap();
        let bytes = BASE64
            .decode(request["request"].as_str().unwrap().as_bytes())
            .unwrap();
        let fuel = request["fuel"].as_u64().unwrap();
        let run = wiki_host::run(&wasm, &code, &bytes, fuel).expect("wiki-host returns a verdict");
        let index = request["index"].as_u64().unwrap() as usize;
        let exact = session.compare(index, run.via_panic, &run.response);
        assert_eq!(exact["error"], Json::Null, "request {index}: {exact}");
        let mut diagnostic = CheckResponse::decode(&run.response).unwrap();
        assert!(diagnostic.is_exact(), "request {index}");
        diagnostic.resolution = Resolution::DiagnosticByName;
        let diagnostic = diagnostic.encode().unwrap();
        let compared = session.compare(index, run.via_panic, &diagnostic);
        assert_eq!(compared["agrees"], false, "request {index}: {compared}");
        assert_eq!(
            compared["error"]["kind"], "resolution",
            "request {index}: {compared}"
        );
        assert_eq!(compared["rebuiltCheck"], Json::Null, "request {index}");
        if request["kind"] == "signed" {
            assert_eq!(exact["agrees"], true, "request {index}: {exact}");
            signed += 1;
        } else {
            upgrade += 1;
        }
    }
    assert_eq!(signed, 9, "every signed check");
    assert!(upgrade > 0, "the upgrade runs too");
}

/// Re-execute request `index` of `report` natively and compare it in `session`.
fn rerun(session: &Session, report: &Json, index: usize) -> Json {
    let request = &report["requests"][index];
    let code: Link = request["code"].as_str().unwrap().parse().unwrap();
    let wasm = fs::read(store().join("blocks").join(code.to_string())).unwrap();
    let bytes = BASE64
        .decode(request["request"].as_str().unwrap().as_bytes())
        .unwrap();
    let fuel = request["fuel"].as_u64().unwrap();
    let run = wiki_host::run(&wasm, &code, &bytes, fuel).expect("wiki-host returns a verdict");
    session.compare(index, run.via_panic, &run.response)
}

/// An exact replay counts as a signed match only if a judgment the snapshot lists for that exact
/// check verifies under the pinned issuer's key (which the root's policy trusts), in the claim's
/// theory. The v2 snapshot's rejected check (`v1 R_swap`, whose judgment is held but not
/// admitted) is republished with its judgment removed, replaced by one from another issuer, by
/// one in the wrong theory, or by one with a tampered signature. Each replay still rebuilds the
/// recorded check byte for byte, yet is `unsigned` (a typed `signature` failure), never
/// `agrees`, and demonstrates no upgrade refusal; the genuine judgment (control) is signed.
#[test]
fn browser_counts_an_exact_replay_as_signed_only_under_a_verified_judgment() {
    use wiki_core::{
        IssuerV1, JudgmentV1, Record, SigningKey, SnapshotV1, issuer_record, sign_judgment,
        test_issuer,
    };
    if !has_store() {
        return;
    }
    let blocks = blocks();
    let block = |link: &Link| {
        blocks
            .iter()
            .find(|(name, _)| *name == link.to_string())
            .map(|(_, bytes)| bytes.clone())
            .unwrap_or_else(|| panic!("no block {link}"))
    };
    let pinned = anchors();
    let v2 = pinned["roots"]
        .as_array()
        .unwrap()
        .iter()
        .find(|root| root["label"] == "v2")
        .expect("the page pins v2")
        .clone();
    let snapshot_link: Link = v2["snapshot"].as_str().unwrap().parse().unwrap();
    let snapshot = SnapshotV1::decode(&block(&snapshot_link)).unwrap();
    let admitted: Vec<Link> = snapshot.admitted.iter().map(|entry| entry.check).collect();
    let (judgment_link, judgment) = snapshot
        .judgments
        .iter()
        .map(|link| (*link, JudgmentV1::decode(&block(link)).unwrap()))
        .find(|(_, judgment)| {
            !admitted.contains(&judgment.check) && snapshot.checks.contains(&judgment.check)
        })
        .expect("v2 holds a judgment it did not admit");
    let check = judgment.check;
    let issuer: Link = pinned["issuer"].as_str().unwrap().parse().unwrap();
    assert_eq!(
        judgment.issuer, issuer,
        "the fixture's judgment is the pinned issuer's"
    );
    let other_theory = *snapshot
        .theories
        .iter()
        .find(|theory| **theory != judgment.context)
        .expect("v2 has two theories");
    let rogue_key = SigningKey::from_bytes(&[7; 32]);
    let rogue: IssuerV1 = issuer_record("rogue issuer", &rogue_key.verifying_key());
    let rogue_link = rogue.cid().unwrap();
    let key = test_issuer::signing_key();
    let mut tampered = judgment.clone();
    tampered.signature[0] ^= 1;
    let cases: Vec<(&str, Option<JudgmentV1>)> = vec![
        ("unsigned", None),
        (
            "wrong issuer",
            Some(sign_judgment(&rogue_key, rogue_link, check, judgment.context).unwrap()),
        ),
        (
            "wrong context",
            Some(sign_judgment(&key, issuer, check, other_theory).unwrap()),
        ),
        ("tampered signature", Some(tampered)),
        ("control", Some(judgment.clone())),
    ];
    for (case, replacement) in cases {
        let mut blocks = blocks.clone();
        let mut add = |bytes: Vec<u8>, link: Link| {
            if !blocks.iter().any(|(name, _)| *name == link.to_string()) {
                blocks.push((link.to_string(), bytes));
            }
        };
        add(rogue.encode().unwrap(), rogue_link);
        let mut republished = snapshot.clone();
        republished.judgments.remove(&judgment_link);
        if let Some(replacement) = &replacement {
            let link = replacement.cid().unwrap();
            add(replacement.encode().unwrap(), link);
            republished.judgments.insert(link);
        }
        let republished_link = republished.cid().unwrap();
        add(republished.encode().unwrap(), republished_link);
        assert_eq!(
            case == "control",
            republished_link == snapshot_link,
            "{case}: only the control republishes the pinned snapshot"
        );
        let mut anchors = pinned.clone();
        anchors["roots"] = json!([{"label": "v2", "snapshot": republished_link.to_string(), "policy": v2["policy"]}]);
        let (session, report) = Session::verify(&bundle_with(anchors, &blocks));
        let session = session.expect("the bundle parses");
        let request = report["requests"]
            .as_array()
            .unwrap()
            .iter()
            .find(|request| request["check"] == check.to_string())
            .unwrap_or_else(|| panic!("{case}: no request for {check}"));
        let index = request["index"].as_u64().unwrap() as usize;
        let compared = rerun(&session, &report, index);
        assert_eq!(compared["error"], Json::Null, "{case}: {compared}");
        let signature_failures: Vec<&Json> = report["failures"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|failure| failure["kind"] == "signature")
            .collect();
        let case_of = &report["upgrades"][0]["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["recorded"] == index)
            .cloned()
            .unwrap_or(Json::Null);
        if case == "control" {
            assert_eq!(request["kind"], "signed", "{case}: {request}");
            assert_eq!(request["judgment"], judgment_link.to_string(), "{case}");
            assert_eq!(compared["agrees"], true, "{case}: {compared}");
            assert_eq!(compared["unsigned"], false, "{case}");
            assert_eq!(
                compared["signed"]["judgment"],
                judgment_link.to_string(),
                "{case}"
            );
            assert!(
                signature_failures.is_empty(),
                "{case}: {signature_failures:?}"
            );
            assert_eq!(case_of["recordedSigned"], true, "{case}: {case_of}");
        } else {
            assert_eq!(request["kind"], "unsigned", "{case}: {request}");
            assert_eq!(request["judgment"], Json::Null, "{case}");
            assert_eq!(compared["agrees"], false, "{case}: {compared}");
            assert_eq!(compared["unsigned"], true, "{case}");
            assert_eq!(compared["signed"], Json::Null, "{case}");
            assert_eq!(report["verified"], false, "{case}");
            assert_eq!(
                signature_failures.len(),
                1,
                "{case}: {:?}",
                report["failures"]
            );
            assert_eq!(case_of["recordedSigned"], false, "{case}: {case_of}");
            println!("{case}: {}", signature_failures[0]["display"]);
        }
        assert_eq!(
            compared["recorded"]["checkAgrees"], true,
            "{case}: the exact replay rebuilds the recorded check: {compared}"
        );
    }
}

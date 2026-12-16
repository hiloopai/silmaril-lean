//! Exercise the public stdin/stdout boundary, including error behavior.
use serde_json::{json, Value};
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

const REQUEST: &str = include_str!("../../../examples/ssa/pure-eq/guarded-request.json");

fn run(data: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_ssa-egg"))
        .arg("request")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(data).unwrap();
    child.wait_with_output().unwrap()
}

fn accepted(req: &Value) -> Value {
    let out = run(&serde_json::to_vec(req).unwrap());
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    for k in ["lhs", "rhs", "premises", "signature"] {
        assert_eq!(doc["certificate"][k], req[k]);
    }
    assert!(doc["certificate"]["nodes"]
        .as_array()
        .unwrap()
        .starts_with(req["nodes"].as_array().unwrap()));
    doc
}

#[test]
fn exact_guarded_certificate() {
    let out = run(REQUEST.as_bytes());
    assert!(out.status.success());
    assert_eq!(
        out.stdout,
        include_bytes!("../../../examples/ssa/pure-eq/guarded.json")
    );
    let mut req: Value = serde_json::from_str(REQUEST).unwrap();
    req["premises"] = json!([]);
    let doc = accepted(&req);
    assert_eq!(doc["search"]["hits"], 0);
    assert_eq!(doc["certificate"]["steps"], json!([]));
}

#[test]
fn slots_chains_and_nonminimal_outputs() {
    let mut req = json!({
        "format":"silmaril.ssa.pure-eq.request.v1",
        "signature":{"width":64,"inputs":["p","q","r"],"unary":["zero","add"],"binary":[]},
        "nodes":[{"input":{"slot":2}},{"input":{"slot":1}},{"input":{"slot":0}},
            {"unary":{"slot":1,"arg":0}},{"unary":{"slot":1,"arg":2}},
            {"unary":{"slot":0,"arg":2}},"zero",{"add":{"left":4,"right":6}}],
        "premises":[{"lhs":2,"rhs":1},{"lhs":1,"rhs":0}],"lhs":3,"rhs":7
    });
    let doc = accepted(&req);
    let steps = doc["certificate"]["steps"].as_array().unwrap();
    for id in 0..2 {
        assert!(steps
            .iter()
            .any(|s| s["reason"]["premise"]["id"] == id && s["reverse"] == true));
    }
    assert!(steps
        .iter()
        .any(|s| s["reason"]["law"]["rule"] == "add-zero" && s["reverse"] == true));
    req["rhs"] = json!(5);
    assert_eq!(accepted(&req)["search"]["hits"], 0);
    req["rhs"] = req["lhs"].clone();
    assert_eq!(accepted(&req)["certificate"]["steps"][0]["reason"], "refl");
}

fn rejects(data: &[u8]) {
    let out = run(data);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert!(!out.stderr.is_empty());
}

#[test]
fn rejects_invalid_wire() {
    for data in [
        REQUEST.replace("\"lhs\": 5", "\"lhs\": 5, \"lhs\": 5"),
        REQUEST.replace("\"slot\":0", "\"slot\":0,\"slot\":0"),
        REQUEST.replace("\"width\":8", "\"width\":8, \"rules\":[]"),
        REQUEST.replace("\"width\":8", "\"width\":1e99"),
        format!("{REQUEST} {{}}"),
        " ".repeat(16_385),
    ] {
        rejects(data.as_bytes());
    }
}

#[test]
fn rejects_invalid_bindings_terms_and_premises() {
    let original: Value = serde_json::from_str(REQUEST).unwrap();
    let mut doubling = vec![json!("zero")];
    for i in 0..5 {
        doubling.push(json!({"add":{"left":i,"right":i}}));
    }
    for (path, value) in [
        ("/format", json!("other")),
        ("/signature/width", json!(0)),
        ("/signature/width", json!(65)),
        (
            "/signature/inputs",
            json!((0..17).map(|i| i.to_string()).collect::<Vec<_>>()),
        ),
        ("/signature/unary/0", json!("a")),
        ("/signature/unary/0", json!("(+ ?x 0)")),
        ("/signature/unary/0", json!("a".repeat(33))),
        ("/nodes", json!(vec!["zero"; 33])),
        ("/nodes", json!(doubling)),
        ("/nodes/1", original["nodes"][0].clone()),
        ("/nodes/0", json!({"input":[0]})),
        ("/nodes/0", json!({"input":{"slot":2}})),
        ("/nodes/2", json!({"load":{"arg":0}})),
        ("/nodes/2", json!({"xor":{"left":2,"right":0}})),
        ("/nodes/2", json!({"xor":{"left":3,"right":0}})),
        ("/nodes/4/unary/slot", json!(1)),
        ("/nodes/5/binary/slot", json!(1)),
        ("/premises/0/rhs", json!(0)),
        ("/premises/0/rhs", json!(2)),
        ("/premises", json!([{"lhs":0,"rhs":1},{"lhs":1,"rhs":0}])),
        ("/premises", json!(vec![original["premises"][0].clone(); 5])),
        ("/lhs", json!(-1)),
        ("/rhs", json!(8)),
    ] {
        let mut req = original.clone();
        *req.pointer_mut(path).unwrap() = value;
        rejects(&serde_json::to_vec(&req).unwrap());
    }
}

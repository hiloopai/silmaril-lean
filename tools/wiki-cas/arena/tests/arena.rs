//! arenaV1 decoding errors, canonical construction, resolution, the NDJSON writer and the
//! checker request records.

use std::collections::BTreeMap;

use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;
use wiki_arena::ndjson::{WriteError, dependency_order, write_ndjson, write_ndjson_by_name};
use wiki_arena::request::{
    CheckRequest, CheckResponse, MAX_ERROR_BYTES, Outcome, RequestError, Resolution, cap_error,
};
use wiki_arena::resolve::{Closure, ResolveError, resolve_arena};
use wiki_arena::{
    ARENA_TYPE, Arena, ArenaBuilder, ArenaError, Decl, DeclKind, Level, Link, Name, Ref, Row, Term,
    drisl_cid,
};

fn s(text: &str) -> Value {
    Value::String(text.into())
}

fn i(n: i64) -> Value {
    Value::Integer(n)
}

fn l(items: Vec<Value>) -> Value {
    Value::List(items)
}

fn row(tag: &str, rest: Vec<Value>) -> Value {
    l([s(tag)].into_iter().chain(rest).collect())
}

fn record(imports: &[Link], rows: Vec<Value>, root: i64, decl: Option<Value>) -> Value {
    let mut map = BTreeMap::from([
        ("$type".to_owned(), s(ARENA_TYPE)),
        (
            "imports".to_owned(),
            l(imports.iter().copied().map(Value::Link).collect()),
        ),
        ("rows".to_owned(), l(rows)),
        ("root".to_owned(), i(root)),
    ]);
    if let Some(decl) = decl {
        map.insert("decl".to_owned(), decl);
    }
    Value::Map(map)
}

fn decl_value(kind: &str, name: &[&str], params: &[&str]) -> Value {
    Value::Map(BTreeMap::from([
        ("kind".to_owned(), s(kind)),
        ("name".to_owned(), l(name.iter().map(|n| s(n)).collect())),
        (
            "levelParams".to_owned(),
            l(params.iter().map(|p| s(p)).collect()),
        ),
    ]))
}

fn decl(kind: DeclKind, name: &str, params: &[&str]) -> Decl {
    Decl {
        kind,
        name: Name::parse(name).expect("a name"),
        level_params: params.iter().map(|p| p.to_string()).collect(),
    }
}

fn type1() -> Level {
    Level::succ(Level::Zero)
}

/// `T.α : Type`.
fn alpha() -> Arena {
    Term::Sort(type1())
        .arena(Some(decl(DeclKind::Axiom, "T.α", &[])))
        .expect("valid")
}

/// `T.le : α → α → Prop`.
fn le(alpha: &Arena) -> Arena {
    let a = || Term::Const(alpha.cid(), vec![]);
    Term::pi(a(), Term::pi(a(), Term::Sort(Level::Zero)))
        .arena(Some(decl(DeclKind::Axiom, "T.le", &[])))
        .expect("valid")
}

fn error(value: Value) -> ArenaError {
    Arena::from_value(&value).expect_err("invalid")
}

#[test]
fn arenas_round_trip_and_name_their_bytes() {
    let alpha = alpha();
    let le = le(&alpha);
    for arena in [&alpha, &le] {
        let bytes = arena.encode();
        assert_eq!(&Arena::decode(&bytes).expect("decode"), arena);
        assert_eq!(arena.cid(), drisl_cid(&bytes));
        assert_eq!(Value::decode(&bytes).expect("drisl"), arena.to_value());
    }
    // le = pi α (pi α (sort 0)): rows const α, sort 0, pi, pi.
    assert_eq!(le.imports(), &[alpha.cid()]);
    assert_eq!(le.rows().len(), 4);
    assert_eq!(le.root(), Ref::new(4).expect("nonzero"));
}

#[test]
fn every_decode_error_is_typed() {
    let a = alpha().cid();
    let sort0 = || row("sort", vec![i(0)]);
    let decl0 = || Some(decl_value("axiom", &["T", "x"], &[]));
    assert!(matches!(
        Arena::decode(&[0xff]),
        Err(ArenaError::Drisl { .. })
    ));
    assert!(matches!(Arena::decode(&[]), Err(ArenaError::Drisl { .. })));
    let Value::Map(mut map) = record(&[], vec![sort0()], 1, None) else {
        unreachable!()
    };
    map.insert("$type".into(), s("inc.compsci.covalence.wiki.arenaV2"));
    assert!(matches!(
        error(Value::Map(map.clone())),
        ArenaError::Type { found: Some(_) }
    ));
    map.remove("$type");
    assert!(matches!(
        error(Value::Map(map.clone())),
        ArenaError::Type { found: None }
    ));
    let Value::Map(mut map) = record(&[], vec![sort0()], 1, None) else {
        unreachable!()
    };
    map.remove("rows");
    assert!(matches!(
        error(Value::Map(map)),
        ArenaError::MissingField { field: "rows", .. }
    ));
    let Value::Map(mut map) = record(&[], vec![sort0()], 1, None) else {
        unreachable!()
    };
    map.insert("aliases".into(), l(vec![]));
    assert!(matches!(
        error(Value::Map(map)),
        ArenaError::UnknownField { .. }
    ));
    assert!(matches!(error(l(vec![])), ArenaError::Shape { .. }));
    assert!(matches!(
        error(record(&[], vec![row("bvar", vec![i(-1)])], 1, None)),
        ArenaError::Shape { .. }
    ));
    assert!(matches!(
        error(record(&[], vec![row("app", vec![i(1)])], 1, None)),
        ArenaError::Shape { .. }
    ));
    assert!(matches!(
        error(record(&[], vec![sort0()], -1, None)),
        ArenaError::Shape { .. }
    ));
    // Zero Refs and ImportIds.
    assert!(matches!(
        error(record(
            &[],
            vec![sort0(), row("app", vec![i(0), i(1)])],
            2,
            None
        )),
        ArenaError::ZeroRef { .. }
    ));
    assert!(matches!(
        error(record(&[], vec![sort0()], 0, None)),
        ArenaError::ZeroRef { .. }
    ));
    assert!(matches!(
        error(record(
            &[a],
            vec![row("const", vec![i(0), l(vec![])])],
            1,
            decl0()
        )),
        ArenaError::ZeroRef { .. }
    ));
    // Self and forward references.
    assert!(matches!(
        error(record(&[], vec![row("app", vec![i(1), i(1)])], 1, None)),
        ArenaError::ForwardRef { .. }
    ));
    assert!(matches!(
        error(record(
            &[],
            vec![row("lam", vec![i(2), i(2)]), sort0()],
            1,
            None
        )),
        ArenaError::ForwardRef { .. }
    ));
    assert!(matches!(
        error(record(
            &[a],
            vec![row("const", vec![i(2), l(vec![])])],
            1,
            decl0()
        )),
        ArenaError::ImportOutOfRange {
            import: 2,
            imports: 1,
            ..
        }
    ));
    assert!(matches!(
        error(record(&[], vec![sort0()], 2, None)),
        ArenaError::RootOutOfRange { root: 2, rows: 1 }
    ));
    assert!(matches!(
        error(record(&[], vec![], 1, None)),
        ArenaError::RootOutOfRange { rows: 0, .. }
    ));
    // Tags.
    assert!(matches!(
        error(record(&[], vec![row("var", vec![i(0)])], 1, None)),
        ArenaError::BadTag { .. }
    ));
    assert!(matches!(
        error(record(
            &[],
            vec![row("sort", vec![row("zero", vec![])])],
            1,
            None
        )),
        ArenaError::BadTag { .. }
    ));
    assert!(matches!(
        error(record(
            &[],
            vec![sort0()],
            1,
            Some(decl_value("def", &["T", "x"], &[]))
        )),
        ArenaError::BadTag { .. }
    ));
    for syntax in ["let", "lit", "proj", "mdata", "fvar", "mvar"] {
        let value = record(&[], vec![row(syntax, vec![i(1)])], 1, None);
        assert!(
            matches!(error(value), ArenaError::Unsupported { .. }),
            "{syntax}"
        );
    }
    assert!(matches!(
        error(record(
            &[],
            vec![row("sort", vec![row("mvar", vec![s("m")])])],
            1,
            None
        )),
        ArenaError::Unsupported { .. }
    ));
    // Names and universe parameters.
    for name in [&[][..], &["T", ""][..], &["T", "a.b"][..]] {
        let value = record(&[], vec![sort0()], 1, Some(decl_value("axiom", name, &[])));
        assert!(
            matches!(error(value), ArenaError::BadName { .. }),
            "{name:?}"
        );
    }
    assert!(matches!(
        error(record(
            &[],
            vec![row("sort", vec![row("param", vec![s("")])])],
            1,
            None
        )),
        ArenaError::BadName { .. }
    ));
    assert!(matches!(
        error(record(
            &[],
            vec![sort0()],
            1,
            Some(decl_value("axiom", &["T", "x"], &["u", "u"]))
        )),
        ArenaError::DuplicateLevelParam { .. }
    ));
    let sort_u = row("sort", vec![row("param", vec![s("u")])]);
    assert!(matches!(
        error(record(
            &[],
            vec![sort_u.clone()],
            1,
            Some(decl_value("axiom", &["T", "x"], &["v"]))
        )),
        ArenaError::UndeclaredLevelParam { .. }
    ));
    assert!(
        Arena::from_value(&record(&[], vec![sort_u], 1, None)).is_ok(),
        "sentences may be universe-polymorphic"
    );
    assert!(matches!(
        error(record(&[], vec![row("bvar", vec![i(0)])], 1, None)),
        ArenaError::OpenTerm
    ));
    // Canonical form.
    let non_canonical = [
        record(&[], vec![sort0(), sort0()], 2, None), // duplicate row
        record(
            &[],
            vec![
                sort0(),
                row("bvar", vec![i(0)]),
                row("lam", vec![i(1), i(1)]),
            ],
            3,
            None,
        ), // unreachable row
        record(
            &[],
            vec![
                row("bvar", vec![i(0)]),
                sort0(),
                row("lam", vec![i(2), i(1)]),
            ],
            3,
            None,
        ), // out of DFS order
        record(&[], vec![sort0(), row("pi", vec![i(1), i(1)])], 1, None), // root is not last
        record(
            &[a, alpha().with_decl(None).expect("valid").cid()],
            vec![row("const", vec![i(1), l(vec![])])],
            1,
            decl0(),
        ), // unused import
    ];
    for (n, value) in non_canonical.into_iter().enumerate() {
        assert!(matches!(error(value), ArenaError::NonCanonical), "case {n}");
    }
    let b = le(&alpha()).cid();
    let two = vec![
        row("const", vec![i(2), l(vec![])]),
        row("const", vec![i(1), l(vec![])]),
        row("app", vec![i(1), i(2)]),
    ];
    assert!(
        matches!(
            error(record(&[a, b], two.clone(), 3, None)),
            ArenaError::NonCanonical
        ),
        "imports not by first use"
    );
    let canonical = vec![
        row("const", vec![i(1), l(vec![])]),
        row("const", vec![i(2), l(vec![])]),
        row("app", vec![i(1), i(2)]),
    ];
    assert!(Arena::from_value(&record(&[b, a], canonical, 3, None)).is_ok());
    let mut level = i(0);
    for _ in 0..121 {
        level = row("succ", vec![level]);
    }
    assert!(matches!(
        error(record(&[], vec![row("sort", vec![level])], 1, None)),
        ArenaError::TooDeep
    ));
}

#[test]
fn construction_is_canonical_whatever_the_order() {
    let alpha = alpha();
    let le = le(&alpha);
    // le x x for x : α, built bottom-up in two different orders.
    let mut first = ArenaBuilder::new();
    let a = first.constant(alpha.cid(), vec![]);
    let l = first.constant(le.cid(), vec![]);
    let x = first.bvar(0);
    let body = first.app(l, x);
    let body = first.app(body, x);
    let root = first.pi(a, body);
    let mut second = ArenaBuilder::new();
    let x2 = second.bvar(0);
    let _unused = second.sort(Level::Zero);
    let l2 = second.constant(le.cid(), vec![]);
    let a2 = second.constant(alpha.cid(), vec![]);
    let body2 = second.app(l2, x2);
    let body2 = second.app(body2, x2);
    let root2 = second.pi(a2, body2);
    let one = first.finish(root, None).expect("valid");
    let two = second.finish(root2, None).expect("valid");
    assert_eq!(one, two);
    assert_eq!(one.encode(), two.encode());
    // Imports by first use: α (the binder type) before le.
    assert_eq!(one.imports(), &[alpha.cid(), le.cid()]);
    let tree = Term::pi(
        Term::Const(alpha.cid(), vec![]),
        Term::app(
            Term::app(Term::Const(le.cid(), vec![]), Term::BVar(0)),
            Term::BVar(0),
        ),
    );
    assert_eq!(tree.arena(None).expect("valid"), one);
    // Hash-consing: the shared bvar is one row.
    assert_eq!(
        one.rows()
            .iter()
            .filter(|r| matches!(r, Row::BVar(0)))
            .count(),
        1
    );
    assert_eq!(one.level_params_used(), Vec::<String>::new());
}

#[test]
fn resolution_checks_cids_and_reports_every_missing_block() {
    let alpha = alpha();
    let le = le(&alpha);
    let mut store: BTreeMap<Link, Bytes> = BTreeMap::new();
    let le_cid = le.cid();
    store.insert(le_cid, Bytes::from(le.encode()));
    let missing = Closure::resolve(&store, [le_cid]).expect_err("α is missing");
    assert!(
        matches!(&missing, ResolveError::Unresolved { missing } if missing == &vec![alpha.cid()])
    );
    assert!(missing.is_retryable());
    store.insert(alpha.cid(), Bytes::from(alpha.encode()));
    let closure = Closure::resolve(&store, [le_cid]).expect("resolves");
    assert_eq!(closure.arenas().len(), 2);
    assert_eq!(resolve_arena(&store, &le_cid).expect("resolves"), le);
    // Corrupted bytes under a CID.
    let mut corrupted = le.encode();
    *corrupted.last_mut().expect("bytes") ^= 1;
    store.insert(le_cid, Bytes::from(corrupted));
    let error = resolve_arena(&store, &le_cid).expect_err("corrupted");
    assert!(matches!(error, ResolveError::CidMismatch { .. }) && error.is_retryable());
    // Valid DRISL that is not an arena is invalid, not retryable.
    let junk = Value::List(vec![]).encode().expect("encode");
    let junk_cid = drisl_cid(&junk);
    store.insert(junk_cid, Bytes::from(junk));
    let error = resolve_arena(&store, &junk_cid).expect_err("not an arena");
    assert!(matches!(error, ResolveError::Invalid { .. }) && !error.is_retryable());
    // A const row importing a non-declaration arena.
    let sentence = alpha.with_decl(None).expect("valid");
    let bad = Term::Const(sentence.cid(), vec![])
        .arena(Some(decl(DeclKind::Axiom, "T.y", &[])))
        .expect("valid");
    let store: BTreeMap<Link, Bytes> = [&sentence, &bad]
        .iter()
        .map(|a| (a.cid(), Bytes::from(a.encode())))
        .collect();
    assert!(matches!(
        Closure::resolve(&store, [bad.cid()]),
        Err(ResolveError::NotADecl { .. })
    ));
}

#[test]
fn the_writer_orders_and_names_declarations() {
    let alpha = alpha();
    let le = le(&alpha);
    let arenas: BTreeMap<Link, Arena> = [&alpha, &le]
        .iter()
        .map(|a| (a.cid(), (*a).clone()))
        .collect();
    assert_eq!(
        dependency_order(&[le.cid(), alpha.cid()], &arenas).expect("order"),
        [alpha.cid(), le.cid()]
    );
    let ndjson = write_ndjson(&[alpha.cid(), le.cid()], None, &arenas).expect("write");
    for line in ndjson.lines() {
        serde_json::from_str::<serde_json::Value>(line).expect("every line is JSON");
    }
    assert!(
        ndjson
            .lines()
            .next()
            .expect("meta")
            .contains("\"version\":\"3.1.0\"")
    );
    assert_eq!(
        ndjson
            .lines()
            .filter(|line| line.starts_with("{\"axiom\""))
            .count(),
        2
    );
    // A declaration named like the claim theorem is refused.
    let claim_named = Term::Sort(type1())
        .arena(Some(decl(DeclKind::Axiom, "_wiki.claim", &[])))
        .expect("valid");
    let sentence = alpha.with_decl(None).expect("valid");
    let arenas: BTreeMap<Link, Arena> = [&claim_named, &sentence]
        .iter()
        .map(|a| (a.cid(), (*a).clone()))
        .collect();
    assert!(matches!(
        write_ndjson(&[claim_named.cid()], Some((&sentence, &sentence)), &arenas),
        Err(WriteError::DuplicateName { .. })
    ));
}

#[test]
fn the_writer_writes_constants_only_for_their_exact_declarations() {
    let alpha = alpha();
    let le = le(&alpha);
    // `T.α : Type 1`: the same name as `alpha`, a different declaration.
    let other = Term::Sort(Level::succ(type1()))
        .arena(Some(decl(DeclKind::Axiom, "T.α", &[])))
        .expect("valid");
    assert_ne!(other.cid(), alpha.cid());
    let arenas: BTreeMap<Link, Arena> = [&alpha, &le, &other]
        .iter()
        .map(|a| (a.cid(), (*a).clone()))
        .collect();
    // `le` imports `alpha`, which is not written: refused, not written by name.
    assert!(
        write_ndjson(&[le.cid()], None, &arenas).is_err(),
        "a constant whose declaration is missing"
    );
    assert!(
        write_ndjson(&[other.cid(), le.cid()], None, &arenas).is_err(),
        "a constant whose declaration is a same-name substitute"
    );
    let sentence = le.with_decl(None).expect("valid");
    assert!(
        write_ndjson(&[other.cid()], Some((&sentence, &sentence)), &arenas).is_err(),
        "a claim constant whose declaration is a same-name substitute"
    );
    assert!(write_ndjson(&[alpha.cid(), le.cid()], None, &arenas).is_ok());
    assert!(matches!(
        write_ndjson(&[le.cid()], None, &arenas),
        Err(WriteError::NotInEnvironment { cid }) if cid == alpha.cid()
    ));
    // The diagnostic projection writes the substitute's name.
    let by_name = write_ndjson_by_name(&[other.cid(), le.cid()], None, &arenas).expect("write");
    assert_eq!(
        by_name
            .lines()
            .filter(|l| l.starts_with("{\"axiom\""))
            .count(),
        2
    );
}

#[test]
fn requests_and_responses_are_canonical_records() {
    let alpha = alpha();
    let le = le(&alpha);
    let blocks = [le.encode(), alpha.encode(), le.encode()].map(Bytes::from);
    let request = CheckRequest::new(
        blocks,
        [le.cid(), alpha.cid()],
        alpha.cid(),
        le.cid(),
        ["b".to_owned(), "a".to_owned()],
        Some(vec![le.cid(), alpha.cid()]),
    );
    assert_eq!(request.blocks.len(), 2);
    let bytes = request.encode().expect("canonical");
    assert_eq!(CheckRequest::decode(&bytes).expect("decode"), request);
    assert_eq!(request.resolution, Resolution::Exact);
    let Value::Map(exact) = request.to_value().expect("canonical") else {
        panic!("a map");
    };
    assert!(!exact.contains_key("resolution"), "exact omits the field");
    let diagnostic = request.clone().diagnostic_by_name();
    let bytes = diagnostic.encode().expect("canonical");
    assert_ne!(bytes, request.encode().expect("canonical"));
    assert_eq!(CheckRequest::decode(&bytes).expect("decode"), diagnostic);
    for value in ["exact", "byName"] {
        let mut map = exact.clone();
        map.insert("resolution".into(), s(value));
        assert!(
            CheckRequest::from_value(&Value::Map(map)).is_err(),
            "resolution {value:?}"
        );
    }
    let mut unsorted = request.clone();
    unsorted.permitted_axioms.reverse();
    assert!(matches!(
        unsorted.encode(),
        Err(RequestError::NotCanonical {
            field: "permittedAxioms"
        })
    ));
    let mut repeated = request.clone();
    repeated.order = Some(vec![le.cid(), le.cid()]);
    assert!(matches!(
        repeated.encode(),
        Err(RequestError::NotCanonical { field: "order" })
    ));
    for (outcome, resolution) in [
        Outcome::Accepted,
        Outcome::Rejected {
            error: "kernel: no".into(),
        },
        Outcome::Unresolved {
            missing: vec![alpha.cid()],
        },
    ]
    .into_iter()
    .flat_map(|o| {
        [
            (o.clone(), Resolution::Exact),
            (o, Resolution::DiagnosticByName),
        ]
    }) {
        let response = CheckResponse {
            outcome,
            axioms_used: vec!["T.le".into(), "T.α".into()],
            dependencies: vec![],
            kernel: Some("k".into()),
            resolution,
        };
        let bytes = response.encode().expect("valid");
        let decoded = CheckResponse::decode(&bytes).expect("decode");
        assert_eq!(decoded, response);
        assert_eq!(decoded.is_exact(), resolution == Resolution::Exact);
    }
    let long = "é".repeat(MAX_ERROR_BYTES);
    let capped = cap_error(&long);
    assert!(capped.len() <= MAX_ERROR_BYTES && capped.ends_with("[truncated]"));
    let too_long = CheckResponse {
        outcome: Outcome::Rejected { error: long },
        axioms_used: vec![],
        dependencies: vec![],
        kernel: None,
        resolution: Resolution::Exact,
    };
    assert!(matches!(
        too_long.encode(),
        Err(RequestError::ErrorTooLong { .. })
    ));
    let empty = CheckResponse {
        outcome: Outcome::Unresolved { missing: vec![] },
        ..too_long
    };
    assert!(empty.encode().is_err());
}

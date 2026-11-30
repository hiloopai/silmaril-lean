//! The lean4export reader on the fixture exports and on unsupported input.

use wiki_arena::DeclKind;
use wiki_arena::leanexport::{Export, ExportError, ImportError};

fn fixture(path: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../fixture/exports")
        .join(path);
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":""}}}"#;

#[test]
fn whole_module_exports_import_every_theorem() {
    let export = Export::parse(&fixture("v1.ndjson")).expect("parse");
    assert_eq!(
        export.theorems(),
        [
            "Wiki.Order.le_trans3",
            "Wiki.Order.le_trans3'",
            "Wiki.Relation.R_swap"
        ]
    );
    let all = export.import_all().expect("import");
    assert_eq!(all[0].sentence, all[1].sentence);
    assert!(all.iter().all(|t| t.lemmas.is_empty()));
    let (axioms, _) = export.import_axioms().expect("axioms");
    assert_eq!(axioms.len(), 7);
    assert!(
        axioms
            .values()
            .all(|a| a.decl().map(|d| d.kind) == Some(DeclKind::Axiom))
    );
    // Arrow binders keep their hygienic source names as aliases, numeric components included.
    let t = &all[0];
    let names: Vec<&str> = t.aliases[&t.sentence.cid()]
        .values()
        .map(|b| b.name.as_str())
        .collect();
    assert!(names.contains(&"a._@._internal._hyg.0"), "{names:?}");
    assert!(
        t.aliases[&t.sentence.cid()]
            .values()
            .all(|b| b.info == "default")
    );
}

#[test]
fn unsupported_input_is_a_typed_error() {
    let name =
        |i: u32, pre: u32, s: &str| format!(r#"{{"in":{i},"str":{{"pre":{pre},"str":"{s}"}}}}"#);
    let base = [
        META.to_owned(),
        name(1, 0, "T"),
        r#"{"il":1,"succ":0}"#.into(),
        r#"{"ie":0,"sort":1}"#.into(),
        r#"{"ie":1,"sort":0}"#.into(),
    ]
    .join("\n");
    // A theorem whose value is a let.
    let with_let = format!(
        "{base}\n{}\n{}\n{}\n",
        name(2, 1, "t"),
        r#"{"ie":2,"letE":{"name":2,"type":0,"value":1,"body":1,"nondep":false}}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":2}}"#
    );
    let export = Export::parse(&with_let).expect("parse");
    assert!(
        matches!(export.import_theorem("T.t"), Err(ImportError::Unsupported { what }) if what == "let")
    );
    // A declaration name with a numeric component.
    let numeric = format!(
        "{base}\n{}\n{}\n",
        r#"{"in":2,"num":{"pre":1,"i":3}}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":1}}"#
    );
    let export = Export::parse(&numeric).expect("parse");
    assert!(matches!(
        export.import_theorem("T.3"),
        Err(ImportError::Unsupported { .. })
    ));
    // A definition used by a theorem is not part of the profile.
    let with_def = format!(
        "{base}\n{}\n{}\n{}\n{}\n{}\n",
        name(2, 1, "d"),
        r#"{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}"#,
        r#"{"const":{"name":2,"us":[]},"ie":2}"#,
        name(3, 1, "t"),
        r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":2}}"#
    );
    let export = Export::parse(&with_def).expect("parse");
    assert!(
        matches!(export.import_theorem("T.t"), Err(ImportError::Unsupported { what }) if what.starts_with("definition"))
    );
    // Indices must be dense and refer backwards.
    assert!(matches!(
        Export::parse(&format!("{META}\n{}", name(2, 0, "x"))),
        Err(ExportError::Format { line: 2, .. })
    ));
    assert!(matches!(
        Export::parse(&format!("{META}\n{}", name(1, 5, "x"))),
        Err(ExportError::Format { .. })
    ));
    assert!(matches!(
        Export::parse("not json"),
        Err(ExportError::Json { line: 1, .. })
    ));
}

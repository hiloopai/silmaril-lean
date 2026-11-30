//! The native checker: kernel panics become rejections; other panics are left alone.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use covalence_lib_data::Bytes;
use wiki_arena::request::{CheckRequest, CheckResponse, Outcome};
use wiki_arena::{Arena, Decl, DeclKind, Level, Link, Name, Term};

static OTHER_PANICS: AtomicUsize = AtomicUsize::new(0);

#[test]
fn kernel_panics_reject_and_other_panics_reach_the_previous_hook() {
    std::panic::set_hook(Box::new(|_| {
        OTHER_PANICS.fetch_add(1, Ordering::SeqCst);
    }));
    // Theory: T.α : Type. Claim: the sentence `α` with proof `α` is not a proposition.
    let alpha = Term::Sort(Level::succ(Level::Zero))
        .arena(Some(Decl {
            kind: DeclKind::Axiom,
            name: Name::parse("T.α").expect("name"),
            level_params: vec![],
        }))
        .expect("valid");
    let sentence = Term::Const(alpha.cid(), vec![]).arena(None).expect("valid");
    let arenas: BTreeMap<Link, &Arena> =
        [(alpha.cid(), &alpha), (sentence.cid(), &sentence)].into();
    let request = CheckRequest::new(
        arenas.values().map(|a| Bytes::from(a.encode())),
        [alpha.cid()],
        sentence.cid(),
        sentence.cid(),
        ["T.α".to_owned()],
        None,
    )
    .encode()
    .expect("encode");
    let response = CheckResponse::decode(&wiki_checker::check(&request)).expect("decode");
    let Outcome::Rejected { error } = &response.outcome else {
        panic!("expected a rejection, got {response:?}");
    };
    assert!(error.starts_with("kernel: "), "{error}");
    assert_eq!(response.axioms_used, ["T.α"]);
    assert_eq!(
        OTHER_PANICS.load(Ordering::SeqCst),
        0,
        "the kernel panic was handled silently"
    );
    assert!(std::panic::catch_unwind(|| panic!("not the kernel")).is_err());
    assert_eq!(
        OTHER_PANICS.load(Ordering::SeqCst),
        1,
        "other panics reach the previous hook"
    );
    let garbage = CheckResponse::decode(&wiki_checker::check(b"garbage")).expect("decode");
    assert!(
        matches!(garbage.outcome, Outcome::Rejected { error } if error.starts_with("request: "))
    );
}

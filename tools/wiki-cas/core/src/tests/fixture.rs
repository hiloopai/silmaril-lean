//! A mock wiki mirroring the DESIGN.md fixture (Wiki.Order and Wiki.Relation, v1 and v2) with
//! mock arenas: any DRISL blocks with the arenaV1 header. Rows are placeholders; the real
//! fixture comes from wiki-arena.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::RwLock;

use covalence_cas_trait::{Error as CasError, Get, Put};
use covalence_lib_cid::{Blake3, Cid};
use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;

use crate::{
    ARENA_TYPE, AdmissionContext, Alias, AliasesV1, Binder, BinderInfo, CheckConfig, CheckInput,
    CheckReport, CheckV1, Checker, CheckerEpoch, CheckerV1, ClaimV1, CorpusV1, Evidence,
    ImportReceiptV1, ImporterProfile, Link, LogicV1, ObjectFormat, Outcome, PolicyV1, Record,
    SigningKey, SourceRevision, StateV1, Store, TheoryV1, Verdict, WitnessV1, sign_judgment,
    test_issuer,
};

/// A CAS whose blocks tests can delete or overwrite with bytes that do not match their key.
#[derive(Default)]
pub(crate) struct TamperCas(RwLock<HashMap<[u8; 32], Bytes>>);

fn digest(key: &Cid) -> Option<[u8; 32]> {
    key.digest().try_into().ok()
}

impl Get for TamperCas {
    fn get_unchecked(&self, key: &Cid) -> Result<Option<Bytes>, CasError> {
        Ok(digest(key).and_then(|digest| self.0.read().unwrap().get(&digest).cloned()))
    }
}

impl Put for TamperCas {
    fn put(&self, bytes: Bytes) -> Result<Cid, CasError> {
        let cid = Cid::from(Blake3::of(&bytes));
        self.0.write().unwrap().insert(digest(&cid).unwrap(), bytes);
        Ok(cid)
    }
}

impl TamperCas {
    pub(crate) fn remove(&self, link: &Link) {
        self.0.write().unwrap().remove(link.digest());
    }

    pub(crate) fn replace(&self, link: &Link, bytes: &[u8]) {
        self.0
            .write()
            .unwrap()
            .insert(*link.digest(), Bytes::copy_from_slice(bytes));
    }

    pub(crate) fn len(&self) -> usize {
        self.0.read().unwrap().len()
    }
}

pub(crate) fn names(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

/// A term arena (no `decl`) importing `imports`, distinguished by `marker`.
pub(crate) fn term(imports: &[Link], marker: i64) -> Value {
    let mut map = BTreeMap::new();
    map.insert("$type".into(), Value::String(ARENA_TYPE.into()));
    map.insert(
        "imports".into(),
        Value::List(imports.iter().map(|link| Value::Link(*link)).collect()),
    );
    map.insert(
        "rows".into(),
        Value::List(vec![Value::List(vec![
            Value::String("bvar".into()),
            Value::Integer(marker),
        ])]),
    );
    map.insert("root".into(), Value::Integer(1));
    Value::Map(map)
}

/// `arena` with a `decl` header.
pub(crate) fn with_decl(arena: &Value, kind: &str, name: &[&str]) -> Value {
    let Value::Map(map) = arena else {
        unreachable!()
    };
    let mut map = map.clone();
    let mut decl = BTreeMap::new();
    decl.insert("kind".into(), Value::String(kind.into()));
    decl.insert(
        "name".into(),
        Value::List(
            name.iter()
                .map(|part| Value::String((*part).into()))
                .collect(),
        ),
    );
    decl.insert("levelParams".into(), Value::List(Vec::new()));
    map.insert("decl".into(), Value::Map(decl));
    Value::Map(map)
}

/// The mock wiki.
pub(crate) struct Wiki {
    pub store: Store<TamperCas>,
    pub key: SigningKey,
    pub issuer: Link,
    pub logic: Link,
    // Wiki.Order (unchanged from v1 to v2 apart from binder names and the new le_trans4).
    pub alpha: Link,
    pub le: Link,
    pub le_trans: Link,
    pub order: Link,
    pub s3: Link,
    pub d3: Link,
    pub c3: Link,
    pub w3a: Link,
    pub w3b: Link,
    pub c4: Link,
    pub w4: Link,
    // Wiki.Relation: R_symm changes from v1 to v2.
    pub beta: Link,
    pub r: Link,
    pub r_symm1: Link,
    pub r_symm2: Link,
    pub rel1: Link,
    pub rel2: Link,
    pub cr1: Link,
    pub cr2: Link,
    pub wr1: Link,
    pub wr2: Link,
    // A witness every honest checker rejects (in the conformance corpus).
    pub wbad: Link,
    pub epoch: CheckerEpoch,
    pub policy: PolicyV1,
    pub policy_link: Link,
    pub receipt: Link,
}

impl Wiki {
    pub(crate) fn new() -> Wiki {
        let store = Store::new(TamperCas::default());
        let put = |value: &Value| store.put_value(value).unwrap();
        let logic = store
            .put(&LogicV1 {
                name: "lean4-kernel".into(),
                profile: "lean4-kernel-v1".into(),
                arena: ARENA_TYPE.into(),
                features: BTreeMap::from([("proofIrrelevance".into(), true)]),
            })
            .unwrap();
        let axiom = |imports: &[Link], marker, name: &[&str]| {
            put(&with_decl(&term(imports, marker), "axiom", name))
        };
        let theory = |decls: &[Link]| {
            store
                .put(&TheoryV1 {
                    logic,
                    decls: decls.iter().copied().collect(),
                })
                .unwrap()
        };
        let claim = |theory, sentence| {
            store
                .put(&ClaimV1 {
                    logic,
                    theory,
                    sentence,
                })
                .unwrap()
        };
        let witness = |claim, proof: &Value| {
            store
                .put(&WitnessV1 {
                    claim,
                    proof: put(proof),
                })
                .unwrap()
        };

        let alpha = axiom(&[], 1, &["Wiki", "Order", "α"]);
        let le = axiom(&[alpha], 2, &["Wiki", "Order", "le"]);
        let le_refl = axiom(&[alpha, le], 3, &["Wiki", "Order", "le_refl"]);
        let le_trans = axiom(&[alpha, le], 4, &["Wiki", "Order", "le_trans"]);
        let order = theory(&[alpha, le, le_refl, le_trans]);
        let s3_value = term(&[alpha, le], 10);
        let s3 = put(&s3_value);
        let d3 = put(&with_decl(
            &s3_value,
            "theorem",
            &["Wiki", "Order", "le_trans3"],
        ));
        let c3 = claim(order, s3);
        let w3a = witness(c3, &term(&[alpha, le, le_trans], 11));
        let w3b = witness(c3, &term(&[alpha, le, le_trans], 12));
        let c4 = claim(order, put(&term(&[alpha, le], 13)));
        let w4 = witness(c4, &term(&[alpha, le, le_trans, d3], 14));
        let wbad = witness(c3, &term(&[alpha, le, le_refl], 15));

        let beta = axiom(&[], 20, &["Wiki", "Relation", "β"]);
        let r = axiom(&[beta], 21, &["Wiki", "Relation", "R"]);
        let r_symm1 = axiom(&[beta, r], 22, &["Wiki", "Relation", "R_symm"]);
        let r_symm2 = axiom(&[beta, r], 23, &["Wiki", "Relation", "R_symm"]);
        let rel1 = theory(&[beta, r, r_symm1]);
        let rel2 = theory(&[beta, r, r_symm2]);
        let sr = put(&term(&[beta, r], 24));
        let cr1 = claim(rel1, sr);
        let cr2 = claim(rel2, sr);
        let wr1 = witness(cr1, &term(&[beta, r, r_symm1], 25));
        let wr2 = witness(cr2, &term(&[beta, r, r_symm2], 26));

        let epoch = epoch_of(&store, b"wiki-checker v1", logic, 1, [w3a, wr2, wbad]);
        let key = test_issuer::signing_key();
        let issuer = store.put(&test_issuer::record()).unwrap();
        let policy = PolicyV1 {
            logic,
            issuers: BTreeSet::from([issuer]),
            checker: epoch.manifest(),
            permitted_axioms: BTreeSet::new(),
            require_fresh_dependencies: true,
        };
        let policy_link = store.put(&policy).unwrap();
        let mut aliases = AliasesV1::default();
        aliases.entries.insert(
            names(&["Wiki", "Order", "le_trans3"]),
            Alias {
                decl: Some(d3),
                claim: Some(c3),
                witness: Some(w3a),
                binders: BTreeMap::from([(
                    1,
                    Binder {
                        name: "w".into(),
                        info: BinderInfo::Default,
                    },
                )]),
                proof_binders: Some(BTreeMap::new()),
            },
        );
        aliases.entries.insert(
            names(&["Wiki", "Order", "le"]),
            Alias {
                decl: Some(le),
                ..Alias::default()
            },
        );
        let aliases = store.put(&aliases).unwrap();
        let receipt = store
            .put(&ImportReceiptV1 {
                source: SourceRevision {
                    object_format: ObjectFormat::Sha1,
                    commit: "0123456789abcdef0123456789abcdef01234567".into(),
                    index: crate::record_link(b"external P08 index root"),
                    tree: crate::record_link(b"external projected tree"),
                },
                importer: ImporterProfile {
                    name: "wiki-import".into(),
                    version: "0.1.0".into(),
                    profile: "lean4-kernel-v1".into(),
                    toolchain: "leanprover/lean4:nightly-2026-10-30".into(),
                },
                theories: BTreeSet::from([order, rel2]),
                claims: BTreeSet::from([c3, c4, cr2]),
                witnesses: BTreeSet::from([w3a, w3b, w4, wr2]),
                aliases,
            })
            .unwrap();
        Wiki {
            store,
            key,
            issuer,
            logic,
            alpha,
            le,
            le_trans,
            order,
            s3,
            d3,
            c3,
            w3a,
            w3b,
            c4,
            w4,
            beta,
            r,
            r_symm1,
            r_symm2,
            rel1,
            rel2,
            cr1,
            cr2,
            wr1,
            wr2,
            wbad,
            epoch,
            policy,
            policy_link,
            receipt,
        }
    }

    /// An accepted check by the fixture epoch.
    pub(crate) fn check(
        &self,
        claim: Link,
        witness: Link,
        deps: &[Link],
        assumptions: &[Link],
    ) -> CheckV1 {
        CheckV1 {
            claim,
            witness,
            checker: self.epoch.manifest(),
            config: CheckConfig {
                permitted_axioms: BTreeSet::new(),
                fuel: 1_000_000,
            },
            assumptions: assumptions.iter().copied().collect(),
            dependencies: deps.iter().copied().collect(),
            outcome: Outcome::Accepted,
            report: CheckReport::default(),
        }
    }

    /// Store `check` and a judgment of it by `key` as `issuer` in `context`.
    pub(crate) fn judge_as(
        &self,
        key: &SigningKey,
        issuer: Link,
        check: &CheckV1,
        context: Link,
    ) -> Link {
        let check = self.store.put(check).unwrap();
        self.store
            .put(&sign_judgment(key, issuer, check, context).unwrap())
            .unwrap()
    }

    /// Store `check` and the test issuer's judgment of it in its claim's theory.
    pub(crate) fn judge(&self, check: &CheckV1) -> Link {
        let theory = self.store.get::<ClaimV1>(&check.claim).unwrap().theory;
        self.judge_as(&self.key, self.issuer, check, theory)
    }

    pub(crate) fn evidence(&self, judgment: Link) -> Evidence {
        Evidence::load(&self.store, &judgment).unwrap()
    }

    pub(crate) fn k3a(&self) -> CheckV1 {
        self.check(
            self.c3,
            self.w3a,
            &[self.alpha, self.le, self.le_trans],
            &[],
        )
    }

    pub(crate) fn k4(&self) -> CheckV1 {
        self.check(
            self.c4,
            self.w4,
            &[self.alpha, self.le, self.le_trans, self.d3],
            &[self.c3],
        )
    }

    pub(crate) fn kr1(&self) -> CheckV1 {
        self.check(self.cr1, self.wr1, &[self.beta, self.r, self.r_symm1], &[])
    }

    pub(crate) fn kr2(&self) -> CheckV1 {
        self.check(self.cr2, self.wr2, &[self.beta, self.r, self.r_symm2], &[])
    }

    /// A context with `theories`, listing `claims`.
    pub(crate) fn context(&self, theories: &[Link], claims: &[Link]) -> AdmissionContext {
        let mut context = AdmissionContext::new(&self.epoch);
        for theory in theories {
            context.add_theory(&self.store, theory).unwrap();
        }
        for claim in claims {
            context.add_claim(*claim);
        }
        context
    }

    /// The v2 snapshot under construction: Order and Relation v2.
    pub(crate) fn v2(&self) -> AdmissionContext {
        self.context(&[self.order, self.rel2], &[self.c3, self.c4, self.cr2])
    }
}

/// Store an epoch: raw code `code`, fixed ABI/semantics/schema blobs, state `version`, and a
/// corpus of `witnesses`.
pub(crate) fn epoch_of<C: Get + Put>(
    store: &Store<C>,
    code: &[u8],
    logic: Link,
    version: u64,
    witnesses: impl IntoIterator<Item = Link>,
) -> CheckerEpoch {
    let corpus = CorpusV1 {
        config: CheckConfig {
            permitted_axioms: BTreeSet::new(),
            fuel: 1_000_000,
        },
        witnesses: witnesses.into_iter().collect(),
    };
    epoch_with(store, code, b"wiki-checker abi v1", logic, version, corpus)
}

pub(crate) fn epoch_with<C: Get + Put>(
    store: &Store<C>,
    code: &[u8],
    abi: &[u8],
    logic: Link,
    version: u64,
    corpus: CorpusV1,
) -> CheckerEpoch {
    let state = StateV1 {
        version,
        corpus: store.put(&corpus).unwrap(),
    };
    let checker = CheckerV1 {
        code: store.put_raw(code.to_vec()).unwrap(),
        abi: store.put_raw(abi.to_vec()).unwrap(),
        theory: logic,
        semantics: store
            .put_raw(&b"wasmi 1 deterministic, fuel metered"[..])
            .unwrap(),
        schema: store
            .put_raw(&b"inc.compsci.covalence.wiki records v1"[..])
            .unwrap(),
        state: store.put(&state).unwrap(),
    };
    store.put(&checker).unwrap();
    CheckerEpoch::new(checker, state, corpus).unwrap()
}

/// Why the mock checker could not decide.
#[derive(Debug, thiserror::Error)]
#[error("unresolved: {0}")]
pub(crate) struct Unresolved(pub &'static str);

/// Honest code accepts exactly `valid` witnesses (reporting `deps[witness]`); other code accepts
/// everything; `stuck` witnesses are unresolved.
#[derive(Default)]
pub(crate) struct MockChecker {
    pub honest: BTreeSet<Link>,
    pub valid: BTreeSet<Link>,
    pub stuck: BTreeSet<Link>,
    pub deps: BTreeMap<Link, BTreeSet<Link>>,
}

impl Checker for MockChecker {
    type Error = Unresolved;

    fn check(&self, input: &CheckInput<'_>) -> Result<Verdict, Unresolved> {
        if self.stuck.contains(&input.witness_link) {
            return Err(Unresolved("fuel exhausted"));
        }
        let accepted = !self.honest.contains(&input.epoch.checker().code)
            || self.valid.contains(&input.witness_link);
        Ok(Verdict {
            outcome: if accepted {
                Outcome::Accepted
            } else {
                Outcome::Rejected
            },
            error: (!accepted).then(|| "type mismatch".to_owned()),
            axioms_used: BTreeSet::new(),
            dependencies: self
                .deps
                .get(&input.witness_link)
                .cloned()
                .unwrap_or_default(),
        })
    }
}

/// The record type's encode/decode round trip.
pub(crate) fn round_trip<R: Record>(record: &R) {
    let bytes = record.encode().unwrap();
    assert_eq!(&R::decode(&bytes).unwrap(), record, "{}", R::NAME);
    assert_eq!(record.cid().unwrap(), crate::record_link(&bytes));
}

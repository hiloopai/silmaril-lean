//! Checker epochs (the `SelfEdit.Manifest` fields), their state and corpus, upgrades and
//! transition certificates and signed transition decisions.

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_dasl::Value;

use super::{
    CheckConfig, Edge, IssuerV1, LogicV1, Outcome, PolicyV1, Record, WitnessV1, wiki_type,
};
use crate::codec::{Fields, SchemaError, Writer};
use crate::link::{Link, LinkKind};

/// `stateV1`: an epoch's immutable state snapshot. `{"$type", "version": n, "corpus": link}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateV1 {
    /// Monotone across installs.
    pub version: u64,
    /// The conformance corpus (`corpusV1`) a successor must agree on.
    pub corpus: Link,
}

impl Record for StateV1 {
    const NAME: &'static str = "stateV1";
    const TYPE: &'static str = wiki_type!("stateV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .nat("version", self.version)
            .link("corpus", &self.corpus)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = StateV1 {
            version: fields.nat("version")?,
            corpus: fields.link("corpus", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        vec![Edge::record::<CorpusV1>(self.corpus)]
    }
}

/// `corpusV1`: the pinned conformance corpus. Witnesses that should be accepted and ones that
/// should be rejected both belong in it.
///
/// `{"$type", "config": {"permittedAxioms", "fuel"}, "witnesses": [link(witnessV1)...]}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusV1 {
    /// The configuration every corpus check runs under.
    pub config: CheckConfig,
    /// The witnesses (sorted, unique).
    pub witnesses: BTreeSet<Link>,
}

impl Record for CorpusV1 {
    const NAME: &'static str = "corpusV1";
    const TYPE: &'static str = wiki_type!("corpusV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .nested("config", self.config.value(Self::NAME))
            .links("witnesses", &self.witnesses)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = CorpusV1 {
            config: CheckConfig::read(fields.map("config")?)?,
            witnesses: fields.links("witnesses", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        self.witnesses
            .iter()
            .copied()
            .map(Edge::record::<WitnessV1>)
            .collect()
    }
}

/// `checkerV1`: an implementation epoch's manifest, the six fields of `SelfEdit.Manifest`.
///
/// `{"$type", "code": link(raw wasm), "abi": link(raw), "theory": link(logicV1),
///   "semantics": link(raw), "schema": link(raw), "state": link(stateV1)}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerV1 {
    /// The checker's WebAssembly module.
    pub code: Link,
    /// Its host ABI description.
    pub abi: Link,
    /// The logic it decides.
    pub theory: Link,
    /// The execution and host semantics its certification assumed.
    pub semantics: Link,
    /// The record schema it reads.
    pub schema: Link,
    /// Its state snapshot (`stateV1`).
    pub state: Link,
}

impl Record for CheckerV1 {
    const NAME: &'static str = "checkerV1";
    const TYPE: &'static str = wiki_type!("checkerV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .link("code", &self.code)
            .link("abi", &self.abi)
            .link("theory", &self.theory)
            .link("semantics", &self.semantics)
            .link("schema", &self.schema)
            .link("state", &self.state)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = CheckerV1 {
            code: fields.link("code", LinkKind::Raw)?,
            abi: fields.link("abi", LinkKind::Raw)?,
            theory: fields.link("theory", LinkKind::Record)?,
            semantics: fields.link("semantics", LinkKind::Raw)?,
            schema: fields.link("schema", LinkKind::Raw)?,
            state: fields.link("state", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        vec![
            Edge::raw(self.code),
            Edge::raw(self.abi),
            Edge::record::<LogicV1>(self.theory),
            Edge::raw(self.semantics),
            Edge::raw(self.schema),
            Edge::record::<StateV1>(self.state),
        ]
    }
}

/// `upgradeV1`: the statement that `before` may be replaced by `after`. Binding both complete
/// manifests by link makes it injective (`SelfEdit.Model.upgrade_injective`): changing any
/// manifest field, including only `abi`, changes this record's link.
///
/// `{"$type", "before": link(checkerV1), "after": link(checkerV1)}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpgradeV1 {
    /// The current epoch's manifest.
    pub before: Link,
    /// The candidate's manifest.
    pub after: Link,
}

impl Record for UpgradeV1 {
    const NAME: &'static str = "upgradeV1";
    const TYPE: &'static str = wiki_type!("upgradeV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .link("before", &self.before)
            .link("after", &self.after)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = UpgradeV1 {
            before: fields.link("before", LinkKind::Record)?,
            after: fields.link("after", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        vec![
            Edge::record::<CheckerV1>(self.before),
            Edge::record::<CheckerV1>(self.after),
        ]
    }
}

/// `certificateV1`: a transition certificate, the candidate's claimed verdict on each corpus
/// witness. Validation recomputes every verdict and never trusts this table.
///
/// `{"$type", "upgrade": link(upgradeV1),
///   "verdicts": [{"witness": link(witnessV1), "outcome": "accepted"|"rejected"}...]}` with
/// `verdicts` sorted by witness link bytes, one entry per witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertificateV1 {
    /// The upgrade certified.
    pub upgrade: Link,
    /// The claimed candidate verdicts.
    pub verdicts: BTreeMap<Link, Outcome>,
}

impl Record for CertificateV1 {
    const NAME: &'static str = "certificateV1";
    const TYPE: &'static str = wiki_type!("certificateV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        let verdicts = self
            .verdicts
            .iter()
            .map(|(witness, outcome)| {
                Writer::map(Self::NAME)
                    .link("witness", witness)
                    .value("outcome", outcome.value())
                    .finish()
            })
            .collect::<Result<Vec<_>, _>>()?;
        Writer::record(Self::TYPE, Self::NAME)
            .link("upgrade", &self.upgrade)
            .value("verdicts", Value::List(verdicts))
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let upgrade = fields.link("upgrade", LinkKind::Record)?;
        let (at, verdicts) = fields.value("verdicts")?;
        let verdicts = at.sorted_by(
            verdicts,
            |at, value| {
                let mut entry = at.map(value)?;
                let witness = entry.link("witness", LinkKind::Record)?;
                let (at, outcome) = entry.value("outcome")?;
                let outcome = Outcome::read(&at, outcome)?;
                entry.finish()?;
                Ok((witness, outcome))
            },
            |last, next| last.0 < next.0,
        )?;
        fields.finish()?;
        Ok(CertificateV1 {
            upgrade,
            verdicts: verdicts.into_iter().collect(),
        })
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = vec![Edge::record::<UpgradeV1>(self.upgrade)];
        edges.extend(self.verdicts.keys().copied().map(Edge::record::<WitnessV1>));
        edges
    }
}

/// `transitionV1`: a signed decision, under the replaced epoch's governing policy, on one exact
/// checker transition. Conformance ([`crate::validate_upgrade`]) is evidence for the decision;
/// only an `accepted` decision by an issuer that policy trusts authorizes
/// [`crate::ActiveEpoch::install`].
///
/// `{"$type", "issuer": link(issuerV1), "policy": link(policyV1), "generation": n,
///   "before": link(checkerV1), "after": link(checkerV1), "upgrade": link(upgradeV1),
///   "certificate": link(certificateV1), "corpus": link(corpusV1),
///   "successorPolicy": link(policyV1), "outcome": "accepted"|"rejected",
///   "signature": bytes(64)}`; the Ed25519 signature covers the canonical DRISL bytes of the
/// same map without `signature` ([`TransitionV1::signing_bytes`]). Its `$type` differs from
/// `judgmentV1`'s, so neither signature verifies as the other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitionV1 {
    /// The signer; must be one of `policy`'s issuers.
    pub issuer: Link,
    /// The policy governing the replaced epoch, under which this is decided.
    pub policy: Link,
    /// The number of installs since genesis at the replaced epoch (anti-ABA: a decision applies
    /// at exactly one point of the history).
    pub generation: u64,
    /// The replaced epoch's manifest.
    pub before: Link,
    /// The candidate's manifest.
    pub after: Link,
    /// The `upgradeV1` statement.
    pub upgrade: Link,
    /// The conformance certificate validated for this upgrade.
    pub certificate: Link,
    /// The candidate's conformance corpus.
    pub corpus: Link,
    /// The policy governing the candidate once installed (its `checker` is `after`).
    pub successor_policy: Link,
    /// `accepted` authorizes the transition; `rejected` declines it.
    pub outcome: Outcome,
    /// The Ed25519 signature.
    pub signature: [u8; 64],
}

impl TransitionV1 {
    fn unsigned(&self) -> Writer {
        Writer::record(Self::TYPE, Self::NAME)
            .link("issuer", &self.issuer)
            .link("policy", &self.policy)
            .nat("generation", self.generation)
            .link("before", &self.before)
            .link("after", &self.after)
            .link("upgrade", &self.upgrade)
            .link("certificate", &self.certificate)
            .link("corpus", &self.corpus)
            .link("successorPolicy", &self.successor_policy)
            .value("outcome", self.outcome.value())
    }

    /// The signed message: canonical DRISL of the decision map without `signature`.
    pub fn signing_bytes(&self) -> Result<Vec<u8>, SchemaError> {
        self.encode()?;
        Ok(self
            .unsigned()
            .finish()?
            .encode()
            .expect("a flat eleven-field map encodes into a Vec"))
    }
}

impl Record for TransitionV1 {
    const NAME: &'static str = "transitionV1";
    const TYPE: &'static str = wiki_type!("transitionV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        self.unsigned().bytes("signature", &self.signature).finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let issuer = fields.link("issuer", LinkKind::Record)?;
        let policy = fields.link("policy", LinkKind::Record)?;
        let generation = fields.nat("generation")?;
        let before = fields.link("before", LinkKind::Record)?;
        let after = fields.link("after", LinkKind::Record)?;
        let upgrade = fields.link("upgrade", LinkKind::Record)?;
        let certificate = fields.link("certificate", LinkKind::Record)?;
        let corpus = fields.link("corpus", LinkKind::Record)?;
        let successor_policy = fields.link("successorPolicy", LinkKind::Record)?;
        let (at, outcome) = fields.value("outcome")?;
        let outcome = Outcome::read(&at, outcome)?;
        let signature = fields.bytes("signature")?;
        fields.finish()?;
        Ok(TransitionV1 {
            issuer,
            policy,
            generation,
            before,
            after,
            upgrade,
            certificate,
            corpus,
            successor_policy,
            outcome,
            signature,
        })
    }

    fn edges(&self) -> Vec<Edge> {
        vec![
            Edge::record::<IssuerV1>(self.issuer),
            Edge::record::<PolicyV1>(self.policy),
            Edge::record::<CheckerV1>(self.before),
            Edge::record::<CheckerV1>(self.after),
            Edge::record::<UpgradeV1>(self.upgrade),
            Edge::record::<CertificateV1>(self.certificate),
            Edge::record::<CorpusV1>(self.corpus),
            Edge::record::<PolicyV1>(self.successor_policy),
        ]
    }
}

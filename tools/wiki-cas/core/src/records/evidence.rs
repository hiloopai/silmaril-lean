//! Check records, issuers, signed judgments and admission policies.

use std::collections::BTreeSet;
use std::fmt;

use covalence_lib_dasl::Value;

use super::{ClaimV1, Edge, Record, TheoryV1, WitnessV1, wiki_type};
use crate::codec::{At, Fields, SchemaError, Writer};
use crate::link::{Link, LinkKind};
use crate::records::CheckerV1;

/// A checker's verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Outcome {
    /// `"accepted"`: the witness proves the claim under the configuration.
    Accepted,
    /// `"rejected"`: it does not (or could not be checked within the configuration).
    Rejected,
}

impl Outcome {
    /// The DRISL string.
    pub const fn as_str(self) -> &'static str {
        match self {
            Outcome::Accepted => "accepted",
            Outcome::Rejected => "rejected",
        }
    }

    pub(crate) fn read(at: &At, value: Value) -> Result<Outcome, SchemaError> {
        match at.string(value)?.as_str() {
            "accepted" => Ok(Outcome::Accepted),
            "rejected" => Ok(Outcome::Rejected),
            _ => Err(at.invalid("must be \"accepted\" or \"rejected\"")),
        }
    }

    pub(crate) fn value(self) -> Value {
        Value::String(self.as_str().into())
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A check configuration: `{"permittedAxioms": [string...], "fuel": n}`.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckConfig {
    /// Axioms the checker may accept a proof under (sorted, unique).
    pub permitted_axioms: BTreeSet<String>,
    /// The fuel budget for one check.
    pub fuel: u64,
}

impl CheckConfig {
    pub(crate) fn read(mut fields: Fields) -> Result<CheckConfig, SchemaError> {
        let config = CheckConfig {
            permitted_axioms: fields.strings("permittedAxioms")?,
            fuel: fields.nat("fuel")?,
        };
        fields.finish()?;
        Ok(config)
    }

    pub(crate) fn value(&self, record: &'static str) -> Result<Value, SchemaError> {
        Writer::map(record)
            .strings("permittedAxioms", &self.permitted_axioms)
            .nat("fuel", self.fuel)
            .finish()
    }
}

/// What a check reported beyond its outcome: `{"axiomsUsed": [string...], "error"?: string}`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CheckReport {
    /// Axioms the accepted proof depends on (sorted, unique).
    pub axioms_used: BTreeSet<String>,
    /// Why the check rejected. Present only on rejected checks.
    pub error: Option<String>,
}

/// `checkV1`: one checker run binding the exact claim, witness, checker epoch, configuration,
/// assumed lemma claims, declarations actually used, and the outcome. Failed checks are records
/// too; an `accepted` value is a report, trusted only through a policy's issuers.
///
/// `{"$type", "claim", "witness", "checker": link(checkerV1), "config": {...},
///   "assumptions": [link(claimV1)...], "dependencies": [link(decl arena)...],
///   "outcome": "accepted"|"rejected", "report": {...}}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckV1 {
    /// The claim checked.
    pub claim: Link,
    /// The witness checked.
    pub witness: Link,
    /// The checker epoch manifest that ran.
    pub checker: Link,
    /// The configuration it ran under.
    pub config: CheckConfig,
    /// Lemma claims the witness assumes (sorted, unique).
    pub assumptions: BTreeSet<Link>,
    /// Declaration arenas the checker actually used (sorted, unique).
    pub dependencies: BTreeSet<Link>,
    /// The verdict.
    pub outcome: Outcome,
    /// What the checker reported.
    pub report: CheckReport,
}

impl Record for CheckV1 {
    const NAME: &'static str = "checkV1";
    const TYPE: &'static str = wiki_type!("checkV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        let report = Writer::map(Self::NAME)
            .strings("axiomsUsed", &self.report.axioms_used)
            .opt_string("error", self.report.error.as_deref())
            .finish();
        Writer::record(Self::TYPE, Self::NAME)
            .link("claim", &self.claim)
            .link("witness", &self.witness)
            .link("checker", &self.checker)
            .nested("config", self.config.value(Self::NAME))
            .links("assumptions", &self.assumptions)
            .links("dependencies", &self.dependencies)
            .value("outcome", self.outcome.value())
            .nested("report", report)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let claim = fields.link("claim", LinkKind::Record)?;
        let witness = fields.link("witness", LinkKind::Record)?;
        let checker = fields.link("checker", LinkKind::Record)?;
        let config = CheckConfig::read(fields.map("config")?)?;
        let assumptions = fields.links("assumptions", LinkKind::Record)?;
        let dependencies = fields.links("dependencies", LinkKind::Record)?;
        let (at, outcome) = fields.value("outcome")?;
        let outcome = Outcome::read(&at, outcome)?;
        let mut report_fields = fields.map("report")?;
        let report = CheckReport {
            axioms_used: report_fields.strings("axiomsUsed")?,
            error: report_fields.opt_nonempty("error")?,
        };
        report_fields.finish()?;
        if outcome == Outcome::Accepted && report.error.is_some() {
            return Err(fields
                .at("report.error")
                .invalid("an accepted check reports no error"));
        }
        fields.finish()?;
        Ok(CheckV1 {
            claim,
            witness,
            checker,
            config,
            assumptions,
            dependencies,
            outcome,
            report,
        })
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = vec![
            Edge::record::<ClaimV1>(self.claim),
            Edge::record::<WitnessV1>(self.witness),
            Edge::record::<CheckerV1>(self.checker),
        ];
        edges.extend(
            self.assumptions
                .iter()
                .copied()
                .map(Edge::record::<ClaimV1>),
        );
        edges.extend(self.dependencies.iter().copied().map(Edge::decl));
        edges
    }
}

/// `issuerV1`: who signs judgments. `{"$type", "name", "publicKey": bytes(32) /*ed25519*/}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssuerV1 {
    /// A display name. Not an identity: the record's link is.
    pub name: String,
    /// The Ed25519 public key.
    pub public_key: [u8; 32],
}

impl Record for IssuerV1 {
    const NAME: &'static str = "issuerV1";
    const TYPE: &'static str = wiki_type!("issuerV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .string("name", &self.name)
            .bytes("publicKey", &self.public_key)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = IssuerV1 {
            name: fields.nonempty("name")?,
            public_key: fields.bytes("publicKey")?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        Vec::new()
    }
}

/// `judgmentV1`: an issuer vouches for a check in a theory context.
///
/// `{"$type", "issuer": link(issuerV1), "check": link(checkV1), "context": link(theoryV1),
///   "signature": bytes(64)}`; the Ed25519 signature covers the canonical DRISL bytes of the same
/// map without `signature` ([`JudgmentV1::signing_bytes`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JudgmentV1 {
    /// The signer.
    pub issuer: Link,
    /// The check vouched for.
    pub check: Link,
    /// The theory the issuer vouches it in; admission requires the claim's theory.
    pub context: Link,
    /// The Ed25519 signature.
    pub signature: [u8; 64],
}

impl JudgmentV1 {
    fn unsigned(&self) -> Writer {
        Writer::record(Self::TYPE, Self::NAME)
            .link("issuer", &self.issuer)
            .link("check", &self.check)
            .link("context", &self.context)
    }

    /// The signed message: canonical DRISL of the judgment map without `signature`.
    pub fn signing_bytes(&self) -> Result<Vec<u8>, SchemaError> {
        self.encode()?;
        Ok(self
            .unsigned()
            .finish()?
            .encode()
            .expect("a four-field map encodes into a Vec"))
    }
}

impl Record for JudgmentV1 {
    const NAME: &'static str = "judgmentV1";
    const TYPE: &'static str = wiki_type!("judgmentV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        self.unsigned().bytes("signature", &self.signature).finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = JudgmentV1 {
            issuer: fields.link("issuer", LinkKind::Record)?,
            check: fields.link("check", LinkKind::Record)?,
            context: fields.link("context", LinkKind::Record)?,
            signature: fields.bytes("signature")?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        vec![
            Edge::record::<IssuerV1>(self.issuer),
            Edge::record::<CheckV1>(self.check),
            Edge::record::<TheoryV1>(self.context),
        ]
    }
}

/// `policyV1`: what a consumer admits.
///
/// `{"$type", "logic": link(logicV1), "issuers": [link(issuerV1)...],
///   "checker": link(checkerV1), "permittedAxioms": [string...], "requireFreshDependencies": bool}`
///
/// `requireFreshDependencies: true` rejects stale evidence: every declaration a check used must
/// be in the claim's theory in the admission context, or be a lemma whose claim the check
/// assumes. `false` trusts the issuer's dependency report (see [`crate::admit`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyV1 {
    /// The only logic admitted.
    pub logic: Link,
    /// Issuers whose judgments count (sorted, unique).
    pub issuers: BTreeSet<Link>,
    /// The checker epoch whose checks count.
    pub checker: Link,
    /// Axioms an admitted proof may use (sorted, unique).
    pub permitted_axioms: BTreeSet<String>,
    /// Whether stale dependencies reject as [`crate::Rejection::Stale`] with their listing.
    /// Admission never depends on it: a used primitive must be in the claim's theory and a used
    /// theorem's claim admitted either way.
    pub require_fresh_dependencies: bool,
}

impl Record for PolicyV1 {
    const NAME: &'static str = "policyV1";
    const TYPE: &'static str = wiki_type!("policyV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .link("logic", &self.logic)
            .links("issuers", &self.issuers)
            .link("checker", &self.checker)
            .strings("permittedAxioms", &self.permitted_axioms)
            .boolean("requireFreshDependencies", self.require_fresh_dependencies)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = PolicyV1 {
            logic: fields.link("logic", LinkKind::Record)?,
            issuers: fields.links("issuers", LinkKind::Record)?,
            checker: fields.link("checker", LinkKind::Record)?,
            permitted_axioms: fields.strings("permittedAxioms")?,
            require_fresh_dependencies: fields.boolean("requireFreshDependencies")?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = vec![Edge::record::<super::LogicV1>(self.logic)];
        edges.extend(self.issuers.iter().copied().map(Edge::record::<IssuerV1>));
        edges.push(Edge::record::<CheckerV1>(self.checker));
        edges
    }
}

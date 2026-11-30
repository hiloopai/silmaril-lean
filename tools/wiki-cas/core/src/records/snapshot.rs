//! Wiki snapshots, import receipts and source aliases.

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_dasl::Value;

use super::{
    CheckV1, CheckerV1, ClaimV1, Edge, JudgmentV1, PolicyV1, Record, TheoryV1, WitnessV1, wiki_type,
};
use crate::codec::{At, Fields, SchemaError, Writer};
use crate::link::{Link, LinkKind};

/// One admission: a claim, the witness and check that justify it, and the judgment admitted.
/// Ordered by claim, then witness, check and judgment link bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AdmittedEntry {
    /// The admitted claim.
    pub claim: Link,
    /// Its witness.
    pub witness: Link,
    /// The accepted check.
    pub check: Link,
    /// The judgment the policy admitted.
    pub judgment: Link,
}

/// `snapshotV1`: one published state of the wiki.
///
/// `{"$type", "source": link(importReceiptV1), "theories", "claims", "witnesses", "checks",
///   "judgments": [link...] (each sorted, unique), "admitted": [{"claim", "witness", "check",
///   "judgment"}...] (sorted, unique, each part listed in its set), "epoch": link(checkerV1),
///   "policy": link(policyV1), "previous"?: link(snapshotV1)}`
///
/// The sets also hold records that were not admitted, such as rejected checks kept for
/// inspection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotV1 {
    /// The import this snapshot was built from.
    pub source: Link,
    /// Theories.
    pub theories: BTreeSet<Link>,
    /// Claims, admitted or not.
    pub claims: BTreeSet<Link>,
    /// Witnesses.
    pub witnesses: BTreeSet<Link>,
    /// Checks, accepted or not.
    pub checks: BTreeSet<Link>,
    /// Judgments.
    pub judgments: BTreeSet<Link>,
    /// What the policy admitted.
    pub admitted: BTreeSet<AdmittedEntry>,
    /// The active checker epoch.
    pub epoch: Link,
    /// The admission policy.
    pub policy: Link,
    /// The snapshot this one succeeds.
    pub previous: Option<Link>,
}

impl Record for SnapshotV1 {
    const NAME: &'static str = "snapshotV1";
    const TYPE: &'static str = wiki_type!("snapshotV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        let admitted = self
            .admitted
            .iter()
            .map(|entry| {
                Writer::map(Self::NAME)
                    .link("claim", &entry.claim)
                    .link("witness", &entry.witness)
                    .link("check", &entry.check)
                    .link("judgment", &entry.judgment)
                    .finish()
            })
            .collect::<Result<Vec<_>, _>>()?;
        Writer::record(Self::TYPE, Self::NAME)
            .link("source", &self.source)
            .links("theories", &self.theories)
            .links("claims", &self.claims)
            .links("witnesses", &self.witnesses)
            .links("checks", &self.checks)
            .links("judgments", &self.judgments)
            .value("admitted", Value::List(admitted))
            .link("epoch", &self.epoch)
            .link("policy", &self.policy)
            .opt_link("previous", self.previous.as_ref())
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let source = fields.link("source", LinkKind::Record)?;
        let theories = fields.links("theories", LinkKind::Record)?;
        let claims = fields.links("claims", LinkKind::Record)?;
        let witnesses = fields.links("witnesses", LinkKind::Record)?;
        let checks = fields.links("checks", LinkKind::Record)?;
        let judgments = fields.links("judgments", LinkKind::Record)?;
        let (at, admitted) = fields.value("admitted")?;
        let admitted = at.sorted(admitted, |at, value| {
            let mut entry = at.map(value)?;
            let read = AdmittedEntry {
                claim: entry.link("claim", LinkKind::Record)?,
                witness: entry.link("witness", LinkKind::Record)?,
                check: entry.link("check", LinkKind::Record)?,
                judgment: entry.link("judgment", LinkKind::Record)?,
            };
            entry.finish()?;
            let listed = claims.contains(&read.claim)
                && witnesses.contains(&read.witness)
                && checks.contains(&read.check)
                && judgments.contains(&read.judgment);
            if !listed {
                return Err(at.invalid(
                    "an admitted claim, witness, check and judgment must each be listed",
                ));
            }
            Ok(read)
        })?;
        let epoch = fields.link("epoch", LinkKind::Record)?;
        let policy = fields.link("policy", LinkKind::Record)?;
        let previous = fields.opt_link("previous", LinkKind::Record)?;
        fields.finish()?;
        Ok(SnapshotV1 {
            source,
            theories,
            claims,
            witnesses,
            checks,
            judgments,
            admitted: admitted.into_iter().collect(),
            epoch,
            policy,
            previous,
        })
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = vec![Edge::record::<ImportReceiptV1>(self.source)];
        edges.extend(self.theories.iter().copied().map(Edge::record::<TheoryV1>));
        edges.extend(self.claims.iter().copied().map(Edge::record::<ClaimV1>));
        edges.extend(
            self.witnesses
                .iter()
                .copied()
                .map(Edge::record::<WitnessV1>),
        );
        edges.extend(self.checks.iter().copied().map(Edge::record::<CheckV1>));
        edges.extend(
            self.judgments
                .iter()
                .copied()
                .map(Edge::record::<JudgmentV1>),
        );
        edges.push(Edge::record::<CheckerV1>(self.epoch));
        edges.push(Edge::record::<PolicyV1>(self.policy));
        edges.extend(self.previous.map(Edge::record::<SnapshotV1>));
        edges
    }
}

/// A Git object format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ObjectFormat {
    /// `"sha1"`: 40 hex digits.
    Sha1,
    /// `"sha256"`: 64 hex digits.
    Sha256,
}

impl ObjectFormat {
    /// The Git name.
    pub const fn as_str(self) -> &'static str {
        match self {
            ObjectFormat::Sha1 => "sha1",
            ObjectFormat::Sha256 => "sha256",
        }
    }

    /// The length of an object ID in hex digits.
    pub const fn hex_len(self) -> usize {
        match self {
            ObjectFormat::Sha1 => 40,
            ObjectFormat::Sha256 => 64,
        }
    }
}

/// The exact source an import read.
///
/// `{"objectFormat": "sha1"|"sha256", "commit": lowercase hex OID, "index": link (the P08 Git
///   object index root), "tree": link (the projected source tree)}`. `index` and `tree` belong to
/// other profiles: the wiki closure names them without following them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceRevision {
    /// The repository's object format.
    pub object_format: ObjectFormat,
    /// The commit's native Git OID, lowercase hex.
    pub commit: String,
    /// The Git object index root.
    pub index: Link,
    /// The projected tree root.
    pub tree: Link,
}

/// The importer and its pinned profile. `{"name", "version", "profile", "toolchain"}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImporterProfile {
    /// The importer, such as `wiki-import`.
    pub name: String,
    /// Its version.
    pub version: String,
    /// The canonicalization profile, such as `lean4-kernel-v1`.
    pub profile: String,
    /// The Lean toolchain it elaborated with.
    pub toolchain: String,
}

/// `importReceiptV1`: what one import of a pinned source revision produced.
///
/// `{"$type", "source": {...}, "importer": {...}, "theories", "claims", "witnesses":
///   [link...] (each sorted, unique), "aliases": link(aliasesV1)}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportReceiptV1 {
    /// The source revision.
    pub source: SourceRevision,
    /// The importer profile.
    pub importer: ImporterProfile,
    /// Theories produced.
    pub theories: BTreeSet<Link>,
    /// Claims produced.
    pub claims: BTreeSet<Link>,
    /// Witnesses produced.
    pub witnesses: BTreeSet<Link>,
    /// Source names and binder names (`aliasesV1`).
    pub aliases: Link,
}

impl Record for ImportReceiptV1 {
    const NAME: &'static str = "importReceiptV1";
    const TYPE: &'static str = wiki_type!("importReceiptV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        let source = Writer::map(Self::NAME)
            .string("objectFormat", self.source.object_format.as_str())
            .string("commit", &self.source.commit)
            .link("index", &self.source.index)
            .link("tree", &self.source.tree)
            .finish();
        let importer = Writer::map(Self::NAME)
            .string("name", &self.importer.name)
            .string("version", &self.importer.version)
            .string("profile", &self.importer.profile)
            .string("toolchain", &self.importer.toolchain)
            .finish();
        Writer::record(Self::TYPE, Self::NAME)
            .nested("source", source)
            .nested("importer", importer)
            .links("theories", &self.theories)
            .links("claims", &self.claims)
            .links("witnesses", &self.witnesses)
            .link("aliases", &self.aliases)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let mut source_fields = fields.map("source")?;
        let (at, format) = source_fields.value("objectFormat")?;
        let object_format = match at.string(format)?.as_str() {
            "sha1" => ObjectFormat::Sha1,
            "sha256" => ObjectFormat::Sha256,
            _ => return Err(at.invalid("must be \"sha1\" or \"sha256\"")),
        };
        let (at, commit) = source_fields.value("commit")?;
        let commit = at.string(commit)?;
        let hex = commit.len() == object_format.hex_len()
            && commit
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte));
        if !hex {
            return Err(at.invalid("must be the object format's lowercase hex object ID"));
        }
        let source = SourceRevision {
            object_format,
            commit,
            index: source_fields.link("index", LinkKind::Record)?,
            tree: source_fields.link("tree", LinkKind::Record)?,
        };
        source_fields.finish()?;
        let mut importer_fields = fields.map("importer")?;
        let importer = ImporterProfile {
            name: importer_fields.nonempty("name")?,
            version: importer_fields.nonempty("version")?,
            profile: importer_fields.nonempty("profile")?,
            toolchain: importer_fields.nonempty("toolchain")?,
        };
        importer_fields.finish()?;
        let record = ImportReceiptV1 {
            source,
            importer,
            theories: fields.links("theories", LinkKind::Record)?,
            claims: fields.links("claims", LinkKind::Record)?,
            witnesses: fields.links("witnesses", LinkKind::Record)?,
            aliases: fields.link("aliases", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = vec![
            Edge::external(self.source.index),
            Edge::external(self.source.tree),
        ];
        edges.extend(self.theories.iter().copied().map(Edge::record::<TheoryV1>));
        edges.extend(self.claims.iter().copied().map(Edge::record::<ClaimV1>));
        edges.extend(
            self.witnesses
                .iter()
                .copied()
                .map(Edge::record::<WitnessV1>),
        );
        edges.push(Edge::record::<AliasesV1>(self.aliases));
        edges
    }
}

/// How Lean elaborates a binder. Binder info is display data, outside canonical rows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    /// Explicit `(x : A)`: the `info` field is omitted.
    #[default]
    Default,
    /// `{x : A}`: `"implicit"`.
    Implicit,
    /// `⦃x : A⦄`: `"strictImplicit"`.
    StrictImplicit,
    /// `[x : A]`: `"instImplicit"`.
    InstImplicit,
}

/// A binder's source name and info, for one `lam` or `pi` row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    /// The source name (possibly empty for an anonymous binder).
    pub name: String,
    /// The binder info.
    pub info: BinderInfo,
}

/// A source declaration's canonical objects and display names.
///
/// `{"name": [string...], "decl"?: link(decl arena), "claim"?: link(claimV1),
///   "witness"?: link(witnessV1), "binders": [binder...], "proofBinders"?: [binder...]}` with
/// `binder := {"row": Ref, "name": string, "info"?: "implicit"|"strictImplicit"|"instImplicit"}`
/// sorted by row. An axiom has `decl`; a theorem has `claim` and `witness` (and `decl` when it is
/// used as a lemma). `binders` names rows of the statement (the claim's sentence, or the axiom's
/// declaration arena); `proofBinders`, present exactly when `witness` is, names rows of the proof.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Alias {
    /// The declaration arena, for axioms and lemmas.
    pub decl: Option<Link>,
    /// The claim, for theorems.
    pub claim: Option<Link>,
    /// The source's witness, for theorems.
    pub witness: Option<Link>,
    /// Statement binder names by one-based row.
    pub binders: BTreeMap<u64, Binder>,
    /// Proof binder names by one-based row, when there is a witness.
    pub proof_binders: Option<BTreeMap<u64, Binder>>,
}

/// `aliasesV1`: source names for canonical objects, keyed by Lean name components and sorted
/// by them. `{"$type", "entries": [alias...]}`
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AliasesV1 {
    /// Aliases by declaration name.
    pub entries: BTreeMap<Vec<String>, Alias>,
}

fn binders_value(binders: &BTreeMap<u64, Binder>) -> Result<Value, SchemaError> {
    let items = binders
        .iter()
        .map(|(row, binder)| {
            let info = match binder.info {
                BinderInfo::Default => None,
                BinderInfo::Implicit => Some("implicit"),
                BinderInfo::StrictImplicit => Some("strictImplicit"),
                BinderInfo::InstImplicit => Some("instImplicit"),
            };
            Writer::map(AliasesV1::NAME)
                .nat("row", *row)
                .string("name", &binder.name)
                .opt_string("info", info)
                .finish()
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::List(items))
}

fn read_binders(at: &At, value: Value) -> Result<BTreeMap<u64, Binder>, SchemaError> {
    let binders = at.sorted_by(
        value,
        |at, value| {
            let mut fields = at.map(value)?;
            let row = fields.nat("row")?;
            if row == 0 {
                return Err(fields.at("row").invalid("rows are one-based"));
            }
            let name = fields.string("name")?;
            let info = match fields.opt_value("info")? {
                None => BinderInfo::Default,
                Some((at, info)) => match at.string(info)?.as_str() {
                    "implicit" => BinderInfo::Implicit,
                    "strictImplicit" => BinderInfo::StrictImplicit,
                    "instImplicit" => BinderInfo::InstImplicit,
                    _ => {
                        return Err(at.invalid(
                            "must be \"implicit\", \"strictImplicit\" or \"instImplicit\" (omit for default)",
                        ));
                    }
                },
            };
            fields.finish()?;
            Ok((row, Binder { name, info }))
        },
        |last, next| last.0 < next.0,
    )?;
    Ok(binders.into_iter().collect())
}

impl Record for AliasesV1 {
    const NAME: &'static str = "aliasesV1";
    const TYPE: &'static str = wiki_type!("aliasesV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        let entries = self
            .entries
            .iter()
            .map(|(name, alias)| {
                let proof_binders = alias.proof_binders.as_ref().map(binders_value).transpose();
                let writer = Writer::map(Self::NAME)
                    .value(
                        "name",
                        Value::List(
                            name.iter()
                                .map(|part| Value::String(part.clone()))
                                .collect(),
                        ),
                    )
                    .opt_link("decl", alias.decl.as_ref())
                    .opt_link("claim", alias.claim.as_ref())
                    .opt_link("witness", alias.witness.as_ref())
                    .nested("binders", binders_value(&alias.binders));
                match proof_binders {
                    Ok(Some(value)) => writer.value("proofBinders", value),
                    Ok(None) => writer,
                    Err(error) => writer.nested("proofBinders", Err(error)),
                }
                .finish()
            })
            .collect::<Result<Vec<_>, _>>()?;
        Writer::record(Self::TYPE, Self::NAME)
            .value("entries", Value::List(entries))
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let (at, entries) = fields.value("entries")?;
        let entries = at.sorted_by(
            entries,
            |at, value| {
                let mut entry = at.map(value)?;
                let (name_at, name) = entry.value("name")?;
                let name = name_at
                    .list(name)?
                    .into_iter()
                    .enumerate()
                    .map(|(index, part)| name_at.item(index).nonempty(part))
                    .collect::<Result<Vec<_>, _>>()?;
                if name.is_empty() {
                    return Err(name_at.invalid("must have at least one component"));
                }
                let decl = entry.opt_link("decl", LinkKind::Record)?;
                let claim = entry.opt_link("claim", LinkKind::Record)?;
                let witness = entry.opt_link("witness", LinkKind::Record)?;
                let (binders_at, binders) = entry.value("binders")?;
                let binders = read_binders(&binders_at, binders)?;
                let proof_binders = entry
                    .opt_value("proofBinders")?
                    .map(|(at, value)| read_binders(&at, value))
                    .transpose()?;
                if decl.is_none() && claim.is_none() {
                    return Err(at.invalid("an alias names a decl, a claim, or both"));
                }
                if witness.is_some() && claim.is_none() {
                    return Err(at.invalid("a witness alias also names its claim"));
                }
                if witness.is_some() != proof_binders.is_some() {
                    return Err(at.invalid("proofBinders is present exactly when witness is"));
                }
                entry.finish()?;
                Ok((
                    name,
                    Alias {
                        decl,
                        claim,
                        witness,
                        binders,
                        proof_binders,
                    },
                ))
            },
            |last, next| last.0 < next.0,
        )?;
        fields.finish()?;
        Ok(AliasesV1 {
            entries: entries.into_iter().collect(),
        })
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = Vec::new();
        for alias in self.entries.values() {
            edges.extend(alias.decl.map(Edge::decl));
            edges.extend(alias.claim.map(Edge::record::<ClaimV1>));
            edges.extend(alias.witness.map(Edge::record::<WitnessV1>));
        }
        edges
    }
}

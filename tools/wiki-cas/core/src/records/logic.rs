//! Logic, theory, claim and witness: the identity core of a wiki statement.

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_dasl::Value;

use super::{Edge, Record, wiki_type};
use crate::codec::{Fields, SchemaError, Writer};
use crate::link::{Link, LinkKind};

/// `logicV1`: the logic and its syntax profile.
///
/// `{"$type", "name": "lean4-kernel", "profile": "lean4-kernel-v1",
///   "arena": "inc.compsci.covalence.wiki.arenaV1", "features": {name: bool}}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicV1 {
    /// The logic, such as `lean4-kernel`.
    pub name: String,
    /// The kernel profile, such as `lean4-kernel-v1`.
    pub profile: String,
    /// The `$type` of the syntax arenas this logic's sentences and proofs use.
    pub arena: String,
    /// Kernel features the profile fixes, such as `{"proofIrrelevance": true}`.
    pub features: BTreeMap<String, bool>,
}

impl Record for LogicV1 {
    const NAME: &'static str = "logicV1";
    const TYPE: &'static str = wiki_type!("logicV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        let features = self
            .features
            .iter()
            .map(|(name, on)| (name.clone(), Value::Bool(*on)))
            .collect();
        Writer::record(Self::TYPE, Self::NAME)
            .string("name", &self.name)
            .string("profile", &self.profile)
            .string("arena", &self.arena)
            .value("features", Value::Map(features))
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let name = fields.nonempty("name")?;
        let profile = fields.nonempty("profile")?;
        let arena = fields.nonempty("arena")?;
        let mut feature_map = fields.map("features")?;
        let mut features = BTreeMap::new();
        for key in feature_map.keys() {
            features.insert(key.clone(), feature_map.boolean(&key)?);
        }
        feature_map.finish()?;
        fields.finish()?;
        Ok(LogicV1 {
            name,
            profile,
            arena,
            features,
        })
    }

    fn edges(&self) -> Vec<Edge> {
        Vec::new()
    }
}

/// `theoryV1`: a logic and a set of declaration arenas (the theory's primitives).
///
/// `{"$type", "logic": link(logicV1), "decls": [link(decl arena)...]}` with `decls` sorted by link
/// bytes, duplicate-free, and closed under imports ([`TheoryV1::closed`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryV1 {
    /// The logic.
    pub logic: Link,
    /// The declaration arenas.
    pub decls: BTreeSet<Link>,
}

/// Reports a declaration arena's imports, for [`TheoryV1::closed`].
pub trait ImportResolver {
    /// Why the imports cannot be reported (for a store, a missing or invalid block).
    type Error;

    /// The imports of the declaration arena `decl`.
    fn imports(&self, decl: &Link) -> Result<Vec<Link>, Self::Error>;
}

/// Why a theory is not closed under imports.
#[derive(Debug, thiserror::Error)]
pub enum TheoryError<E> {
    /// A declaration imports one outside the theory.
    #[error("{decl} imports {import}, which is not in the theory")]
    NotClosed {
        /// The importing declaration.
        decl: Link,
        /// The import outside the theory.
        import: Link,
    },
    /// A declaration's imports could not be read.
    #[error("cannot read the imports of {decl}")]
    Resolve {
        /// The declaration.
        decl: Link,
        /// The resolver's error.
        #[source]
        source: E,
    },
}

impl TheoryV1 {
    /// Check that every import of every declaration is itself a declaration of the theory.
    pub fn closed<R: ImportResolver>(&self, resolver: &R) -> Result<(), TheoryError<R::Error>> {
        for decl in &self.decls {
            let imports = resolver
                .imports(decl)
                .map_err(|source| TheoryError::Resolve {
                    decl: *decl,
                    source,
                })?;
            if let Some(import) = imports
                .into_iter()
                .find(|import| !self.decls.contains(import))
            {
                return Err(TheoryError::NotClosed {
                    decl: *decl,
                    import,
                });
            }
        }
        Ok(())
    }
}

impl Record for TheoryV1 {
    const NAME: &'static str = "theoryV1";
    const TYPE: &'static str = wiki_type!("theoryV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .link("logic", &self.logic)
            .links("decls", &self.decls)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = TheoryV1 {
            logic: fields.link("logic", LinkKind::Record)?,
            decls: fields.links("decls", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        let mut edges = vec![Edge::record::<LogicV1>(self.logic)];
        edges.extend(self.decls.iter().copied().map(Edge::decl));
        edges
    }
}

/// `claimV1`: a sentence under a logic and theory. Its identity excludes proofs, names and
/// verdicts.
///
/// `{"$type", "logic": link(logicV1), "theory": link(theoryV1), "sentence": link(term arena)}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimV1 {
    /// The logic.
    pub logic: Link,
    /// The theory.
    pub theory: Link,
    /// The sentence: an `arenaV1` without `decl` whose root is the proposition.
    pub sentence: Link,
}

impl Record for ClaimV1 {
    const NAME: &'static str = "claimV1";
    const TYPE: &'static str = wiki_type!("claimV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .link("logic", &self.logic)
            .link("theory", &self.theory)
            .link("sentence", &self.sentence)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = ClaimV1 {
            logic: fields.link("logic", LinkKind::Record)?,
            theory: fields.link("theory", LinkKind::Record)?,
            sentence: fields.link("sentence", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        vec![
            Edge::record::<LogicV1>(self.logic),
            Edge::record::<TheoryV1>(self.theory),
            Edge::term(self.sentence),
        ]
    }
}

/// `witnessV1`: a proof term offered for a claim. One claim may have many witnesses.
///
/// `{"$type", "claim": link(claimV1), "proof": link(term arena)}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessV1 {
    /// The claim.
    pub claim: Link,
    /// The proof: an `arenaV1` without `decl`.
    pub proof: Link,
}

impl Record for WitnessV1 {
    const NAME: &'static str = "witnessV1";
    const TYPE: &'static str = wiki_type!("witnessV1");

    fn to_value(&self) -> Result<Value, SchemaError> {
        Writer::record(Self::TYPE, Self::NAME)
            .link("claim", &self.claim)
            .link("proof", &self.proof)
            .finish()
    }

    fn from_value(value: Value) -> Result<Self, SchemaError> {
        let mut fields = Fields::record(value, Self::TYPE, Self::NAME)?;
        let record = WitnessV1 {
            claim: fields.link("claim", LinkKind::Record)?,
            proof: fields.link("proof", LinkKind::Record)?,
        };
        fields.finish()?;
        Ok(record)
    }

    fn edges(&self) -> Vec<Edge> {
        vec![Edge::record::<ClaimV1>(self.claim), Edge::term(self.proof)]
    }
}

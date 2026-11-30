//! checkRequestV1 and checkResponseV1: the checker ABI's request and response records.

use std::collections::BTreeMap;
use std::fmt;

use covalence_lib_dasl::Value;
use covalence_lib_data::Bytes;

use crate::arena::{ArenaError, Link, drisl_cid};
use crate::value::{closed, field, link, list, string};

/// The `$type` of a request.
pub const REQUEST_TYPE: &str = "inc.compsci.covalence.wiki.checkRequestV1";
/// The `$type` of a response.
pub const RESPONSE_TYPE: &str = "inc.compsci.covalence.wiki.checkResponseV1";
/// The longest `error` a response may carry, in bytes.
pub const MAX_ERROR_BYTES: usize = 2048;
/// The `resolution` value of a diagnostic request or response; exact ones omit the field.
pub const DIAGNOSTIC_BY_NAME: &str = "diagnosticByName";

/// How a checker resolves the declarations the sentence and proof import.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Resolution {
    /// Every import is the environment's declaration of exactly that CID; an import the
    /// environment does not hold by CID makes the check [`Outcome::Unresolved`]. The only
    /// resolution whose verdicts are admissible evidence.
    #[default]
    Exact,
    /// Diagnostic rechecking under a different context: a constant means the environment's
    /// declaration of its name, whatever the import's CID. Encoded as
    /// `resolution: "diagnosticByName"` in the request and echoed in the response. Its
    /// verdicts are about a different environment than the proof names and are never
    /// admissible exact-input evidence.
    DiagnosticByName,
}

/// What a checker is asked to check: `proof` proves `sentence` in `theory`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRequest {
    /// DRISL bytes of every arena in the closure, sorted by CID, without repeats.
    pub blocks: Vec<Bytes>,
    /// The theory's declaration arenas, sorted, without repeats.
    pub theory: Vec<Link>,
    /// The sentence arena.
    pub sentence: Link,
    /// The proof arena.
    pub proof: Link,
    /// Axiom names (dotted) the proof may use, sorted, without repeats.
    pub permitted_axioms: Vec<String>,
    /// If present, the exact declarations of the kernel environment, in this order.
    pub order: Option<Vec<Link>>,
    /// How imports resolve; [`Resolution::Exact`] unless built with
    /// [`CheckRequest::diagnostic_by_name`].
    pub resolution: Resolution,
}

impl CheckRequest {
    /// A request with its sets sorted and deduplicated.
    pub fn new(
        blocks: impl IntoIterator<Item = Bytes>,
        theory: impl IntoIterator<Item = Link>,
        sentence: Link,
        proof: Link,
        permitted_axioms: impl IntoIterator<Item = String>,
        order: Option<Vec<Link>>,
    ) -> CheckRequest {
        let blocks: BTreeMap<Link, Bytes> =
            blocks.into_iter().map(|b| (drisl_cid(&b), b)).collect();
        let mut theory: Vec<Link> = theory.into_iter().collect();
        theory.sort();
        theory.dedup();
        let mut permitted_axioms: Vec<String> = permitted_axioms.into_iter().collect();
        permitted_axioms.sort();
        permitted_axioms.dedup();
        CheckRequest {
            blocks: blocks.into_values().collect(),
            theory,
            sentence,
            proof,
            permitted_axioms,
            order,
            resolution: Resolution::Exact,
        }
    }

    /// This request as a [`Resolution::DiagnosticByName`] recheck. Its response says so and
    /// is never admissible exact-input evidence.
    pub fn diagnostic_by_name(self) -> CheckRequest {
        CheckRequest {
            resolution: Resolution::DiagnosticByName,
            ..self
        }
    }

    /// The DASL value, if the request is canonical.
    pub fn to_value(&self) -> Result<Value, RequestError> {
        self.check()?;
        let links = |links: &[Link]| Value::List(links.iter().copied().map(Value::Link).collect());
        let mut map = BTreeMap::from([
            ("$type".to_owned(), Value::String(REQUEST_TYPE.into())),
            (
                "blocks".to_owned(),
                Value::List(self.blocks.iter().cloned().map(Value::Bytes).collect()),
            ),
            ("theory".to_owned(), links(&self.theory)),
            ("sentence".to_owned(), Value::Link(self.sentence)),
            ("proof".to_owned(), Value::Link(self.proof)),
            (
                "permittedAxioms".to_owned(),
                Value::List(
                    self.permitted_axioms
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            ),
        ]);
        if let Some(order) = &self.order {
            map.insert("order".to_owned(), links(order));
        }
        insert_resolution(&mut map, self.resolution);
        Ok(Value::Map(map))
    }

    /// The DRISL bytes, if the request is canonical.
    pub fn encode(&self) -> Result<Vec<u8>, RequestError> {
        self.to_value()?
            .encode()
            .map_err(|source| RequestError::Drisl { source })
    }

    /// Decode and validate DRISL bytes.
    pub fn decode(bytes: &[u8]) -> Result<CheckRequest, RequestError> {
        let value = Value::decode(bytes).map_err(|source| RequestError::Drisl { source })?;
        CheckRequest::from_value(&value)
    }

    /// Decode and validate a DASL value.
    pub fn from_value(value: &Value) -> Result<CheckRequest, RequestError> {
        let at = "request";
        let map = closed(
            value,
            at,
            &[
                "$type",
                "blocks",
                "theory",
                "sentence",
                "proof",
                "permittedAxioms",
                "order",
                "resolution",
            ],
        )?;
        check_type(map, REQUEST_TYPE)?;
        let blocks = list(field(map, at, "blocks")?, "blocks")?
            .iter()
            .enumerate()
            .map(|(i, item)| match item {
                Value::Bytes(bytes) => Ok(bytes.clone()),
                _ => Err(RequestError::from(ArenaError::Shape {
                    at: format!("blocks[{i}]"),
                    expected: "bytes",
                })),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let request = CheckRequest {
            blocks,
            theory: links(field(map, at, "theory")?, "theory")?,
            sentence: link(field(map, at, "sentence")?, "sentence")?,
            proof: link(field(map, at, "proof")?, "proof")?,
            permitted_axioms: strings(field(map, at, "permittedAxioms")?, "permittedAxioms")?,
            order: map.get("order").map(|v| links(v, "order")).transpose()?,
            resolution: resolution(map)?,
        };
        request.check()?;
        Ok(request)
    }

    fn check(&self) -> Result<(), RequestError> {
        let cids: Vec<Link> = self.blocks.iter().map(|b| drisl_cid(b)).collect();
        ascending(&cids, "blocks")?;
        ascending(&self.theory, "theory")?;
        ascending(&self.permitted_axioms, "permittedAxioms")?;
        if let Some(order) = &self.order {
            let mut sorted = order.clone();
            sorted.sort();
            if sorted.windows(2).any(|w| w[0] == w[1]) {
                return Err(RequestError::NotCanonical { field: "order" });
            }
        }
        Ok(())
    }
}

/// A checker's verdict, or why there is none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The kernel accepted the proof.
    Accepted,
    /// The proof, its arenas or the request were rejected.
    Rejected {
        /// Why, at most [`MAX_ERROR_BYTES`] bytes.
        error: String,
    },
    /// Blocks are missing, or (with [`Resolution::Exact`]) the environment does not hold an
    /// imported declaration by its exact CID. Not a verdict: never store or cache it as one.
    Unresolved {
        /// The CIDs with no block or no exact declaration in the environment, sorted.
        missing: Vec<Link>,
    },
}

/// What a checker answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckResponse {
    /// The verdict.
    pub outcome: Outcome,
    /// Names of the axiom-kind declarations the sentence and proof reach, sorted.
    pub axioms_used: Vec<String>,
    /// Declaration arenas the sentence and proof reach, sorted.
    pub dependencies: Vec<Link>,
    /// An optional kernel identification (reported by successor checkers).
    pub kernel: Option<String>,
    /// The request's resolution, echoed. Only a [`Resolution::Exact`] response is admissible
    /// evidence; see [`CheckResponse::is_exact`].
    pub resolution: Resolution,
}

impl CheckResponse {
    /// Whether this response answers an exact-input check: the only kind whose outcome may be
    /// used as admissible evidence.
    pub fn is_exact(&self) -> bool {
        self.resolution == Resolution::Exact
    }

    /// The DASL value, if the response is valid.
    pub fn to_value(&self) -> Result<Value, RequestError> {
        self.check()?;
        let mut map = BTreeMap::from([
            ("$type".to_owned(), Value::String(RESPONSE_TYPE.into())),
            (
                "axiomsUsed".to_owned(),
                Value::List(
                    self.axioms_used
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            ),
            (
                "dependencies".to_owned(),
                Value::List(self.dependencies.iter().copied().map(Value::Link).collect()),
            ),
        ]);
        let outcome = match &self.outcome {
            Outcome::Accepted => "accepted",
            Outcome::Rejected { error } => {
                map.insert("error".to_owned(), Value::String(error.clone()));
                "rejected"
            }
            Outcome::Unresolved { missing } => {
                map.insert(
                    "missing".to_owned(),
                    Value::List(missing.iter().copied().map(Value::Link).collect()),
                );
                "unresolved"
            }
        };
        map.insert("outcome".to_owned(), Value::String(outcome.into()));
        if let Some(kernel) = &self.kernel {
            map.insert("kernel".to_owned(), Value::String(kernel.clone()));
        }
        insert_resolution(&mut map, self.resolution);
        Ok(Value::Map(map))
    }

    /// The DRISL bytes, if the response is valid.
    pub fn encode(&self) -> Result<Vec<u8>, RequestError> {
        self.to_value()?
            .encode()
            .map_err(|source| RequestError::Drisl { source })
    }

    /// Decode and validate DRISL bytes.
    pub fn decode(bytes: &[u8]) -> Result<CheckResponse, RequestError> {
        let value = Value::decode(bytes).map_err(|source| RequestError::Drisl { source })?;
        CheckResponse::from_value(&value)
    }

    /// Decode and validate a DASL value.
    pub fn from_value(value: &Value) -> Result<CheckResponse, RequestError> {
        let at = "response";
        let map = closed(
            value,
            at,
            &[
                "$type",
                "outcome",
                "error",
                "missing",
                "axiomsUsed",
                "dependencies",
                "kernel",
                "resolution",
            ],
        )?;
        check_type(map, RESPONSE_TYPE)?;
        let error = map
            .get("error")
            .map(|v| string(v, "error").map(str::to_owned))
            .transpose()?;
        let missing = map
            .get("missing")
            .map(|v| links(v, "missing"))
            .transpose()?;
        let outcome = match (
            string(field(map, at, "outcome")?, "outcome")?,
            error,
            missing,
        ) {
            ("accepted", None, None) => Outcome::Accepted,
            ("rejected", Some(error), None) => Outcome::Rejected { error },
            ("unresolved", None, Some(missing)) => Outcome::Unresolved { missing },
            (outcome, ..) => {
                return Err(RequestError::Outcome {
                    outcome: outcome.to_owned(),
                });
            }
        };
        let response = CheckResponse {
            outcome,
            axioms_used: strings(field(map, at, "axiomsUsed")?, "axiomsUsed")?,
            dependencies: links(field(map, at, "dependencies")?, "dependencies")?,
            kernel: map
                .get("kernel")
                .map(|v| string(v, "kernel").map(str::to_owned))
                .transpose()?,
            resolution: resolution(map)?,
        };
        response.check()?;
        Ok(response)
    }

    fn check(&self) -> Result<(), RequestError> {
        ascending(&self.axioms_used, "axiomsUsed")?;
        ascending(&self.dependencies, "dependencies")?;
        match &self.outcome {
            Outcome::Rejected { error } if error.len() > MAX_ERROR_BYTES => {
                Err(RequestError::ErrorTooLong { len: error.len() })
            }
            Outcome::Unresolved { missing } if missing.is_empty() => {
                Err(RequestError::NotCanonical { field: "missing" })
            }
            Outcome::Unresolved { missing } => ascending(missing, "missing"),
            _ => Ok(()),
        }
    }
}

/// `message`, cut to at most [`MAX_ERROR_BYTES`] bytes at a character boundary.
pub fn cap_error(message: &str) -> String {
    const MARK: &str = " [truncated]";
    if message.len() <= MAX_ERROR_BYTES {
        return message.to_owned();
    }
    let mut end = MAX_ERROR_BYTES - MARK.len();
    while !message.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}{MARK}", &message[..end])
}

fn insert_resolution(map: &mut BTreeMap<String, Value>, resolution: Resolution) {
    if resolution == Resolution::DiagnosticByName {
        map.insert(
            "resolution".to_owned(),
            Value::String(DIAGNOSTIC_BY_NAME.into()),
        );
    }
}

/// The `resolution` field: absent for exact, `"diagnosticByName"` for diagnostic; any other
/// value (including an explicit `"exact"`, which has a shorter encoding) is refused.
fn resolution(map: &BTreeMap<String, Value>) -> Result<Resolution, RequestError> {
    match map.get("resolution") {
        None => Ok(Resolution::Exact),
        Some(value) => match string(value, "resolution")? {
            DIAGNOSTIC_BY_NAME => Ok(Resolution::DiagnosticByName),
            _ => Err(RequestError::NotCanonical {
                field: "resolution",
            }),
        },
    }
}

fn check_type(map: &BTreeMap<String, Value>, expected: &str) -> Result<(), RequestError> {
    match map.get("$type") {
        Some(Value::String(found)) if found == expected => Ok(()),
        Some(Value::String(found)) => Err(RequestError::Type {
            found: Some(found.clone()),
        }),
        _ => Err(RequestError::Type { found: None }),
    }
}

fn links(value: &Value, at: &str) -> Result<Vec<Link>, RequestError> {
    Ok(list(value, at)?
        .iter()
        .enumerate()
        .map(|(i, item)| link(item, &format!("{at}[{i}]")))
        .collect::<Result<_, _>>()?)
}

fn strings(value: &Value, at: &str) -> Result<Vec<String>, RequestError> {
    Ok(list(value, at)?
        .iter()
        .enumerate()
        .map(|(i, item)| string(item, &format!("{at}[{i}]")).map(str::to_owned))
        .collect::<Result<_, _>>()?)
}

fn ascending<T: Ord>(items: &[T], field: &'static str) -> Result<(), RequestError> {
    if items.windows(2).all(|w| w[0] < w[1]) {
        Ok(())
    } else {
        Err(RequestError::NotCanonical { field })
    }
}

/// Why a request or response is invalid.
#[derive(Debug)]
#[non_exhaustive]
pub enum RequestError {
    /// Not one strict DRISL value.
    Drisl {
        /// The DRISL error.
        source: covalence_lib_dasl::Error,
    },
    /// The wrong `$type`.
    Type {
        /// The `$type` found, if any.
        found: Option<String>,
    },
    /// A missing, unknown or ill-typed field.
    Field {
        /// The field error.
        source: ArenaError,
    },
    /// A set is unsorted or has repeats, `order` has repeats, or `missing` is empty.
    NotCanonical {
        /// The field.
        field: &'static str,
    },
    /// `outcome` is unknown or does not match `error` / `missing`.
    Outcome {
        /// The outcome found.
        outcome: String,
    },
    /// `error` is longer than [`MAX_ERROR_BYTES`].
    ErrorTooLong {
        /// Its length.
        len: usize,
    },
}

impl From<ArenaError> for RequestError {
    fn from(source: ArenaError) -> Self {
        RequestError::Field { source }
    }
}

impl fmt::Display for RequestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RequestError::Drisl { source } => write!(f, "not one strict DRISL value: {source}"),
            RequestError::Type { found: Some(found) } => write!(f, "unexpected $type {found:?}"),
            RequestError::Type { found: None } => write!(f, "$type is missing"),
            RequestError::Field { source } => write!(f, "{source}"),
            RequestError::NotCanonical { field } => {
                write!(
                    f,
                    "{field} must be sorted, without repeats, and non-empty where required"
                )
            }
            RequestError::Outcome { outcome } => {
                write!(
                    f,
                    "outcome {outcome:?} is unknown or inconsistent with error/missing"
                )
            }
            RequestError::ErrorTooLong { len } => {
                write!(f, "error is {len} bytes, over {MAX_ERROR_BYTES}")
            }
        }
    }
}

impl std::error::Error for RequestError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            RequestError::Drisl { source } => Some(source),
            RequestError::Field { source } => Some(source),
            _ => None,
        }
    }
}

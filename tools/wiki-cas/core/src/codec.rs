//! Strict DRISL decoding and the closed-map reader and writer every record uses.
//!
//! Decoding is fail-closed: bytes must be exactly one canonical DRISL value (re-encoding gives
//! the same bytes), a record must be a map with its exact `$type`, every field must be known,
//! optional fields are omitted rather than null, links must be links of the expected kind, and
//! set-valued lists must be strictly ascending (sorted and duplicate-free).

use std::collections::{BTreeMap, BTreeSet};

use covalence_lib_dasl::Value;

use crate::link::{Link, LinkKind};

/// Why bytes are not a valid record.
#[derive(Debug, thiserror::Error)]
pub enum DecodeError {
    /// The bytes are not exactly one DRISL value.
    #[error("invalid DRISL")]
    Drisl(#[source] covalence_lib_dasl::Error),
    /// The bytes decode, but are not the canonical encoding of their value.
    #[error("DRISL is not canonical")]
    NonCanonical,
    /// The value is not a valid record of the expected type.
    #[error(transparent)]
    Schema(#[from] SchemaError),
}

/// Why a DASL value is not a valid record. `field` is a path such as `config.fuel` or
/// `admitted[2].claim`.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SchemaError {
    /// The value (or a nested field) is not a map.
    #[error("{record}{}: not a map", at(field))]
    NotMap {
        /// The record type being read.
        record: &'static str,
        /// Where, or empty for the record itself.
        field: String,
    },
    /// The `$type` is missing or names another type.
    #[error("expected $type {expected}, found {actual:?}")]
    WrongType {
        /// The expected `$type`.
        expected: &'static str,
        /// The `$type` found, if it is a string.
        actual: Option<String>,
    },
    /// A required field is absent.
    #[error("{record}.{field}: missing")]
    Missing {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
    },
    /// A field is not part of the closed field set.
    #[error("{record}.{field}: unknown field")]
    Unknown {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
    },
    /// A field is null; optional fields are omitted instead.
    #[error("{record}.{field}: null (optional fields are omitted, never null)")]
    Null {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
    },
    /// A field holds another kind of value.
    #[error("{record}.{field}: expected {expected}")]
    Shape {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
        /// What it should hold.
        expected: &'static str,
    },
    /// A link has another codec or hash than the field requires.
    #[error("{record}.{field}: {link} is not a {expected:?} link")]
    LinkFormat {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
        /// The offending link.
        link: Link,
        /// The kind the field requires.
        expected: LinkKind,
    },
    /// A set-valued list is unsorted or has duplicates.
    #[error("{record}.{field}: set is not strictly ascending")]
    Unsorted {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
    },
    /// A field's value breaks a rule of its type.
    #[error("{record}.{field}: {reason}")]
    Invalid {
        /// The record type being read.
        record: &'static str,
        /// The field.
        field: String,
        /// The rule.
        reason: &'static str,
    },
}

fn at(field: &str) -> String {
    if field.is_empty() {
        String::new()
    } else {
        format!(".{field}")
    }
}

/// Decode exactly one canonical DRISL value: the DRISL rules of `covalence-lib-dasl` (minimal
/// heads, sorted unique keys, no floats, tag 42 only, no trailing bytes) and, in addition,
/// re-encoding must reproduce `bytes`.
pub fn decode_canonical(bytes: &[u8]) -> Result<Value, DecodeError> {
    let value = Value::decode(bytes).map_err(DecodeError::Drisl)?;
    let again = value.encode().map_err(DecodeError::Drisl)?;
    if again != bytes {
        return Err(DecodeError::NonCanonical);
    }
    Ok(value)
}

/// A field position, for errors.
#[derive(Clone, Debug)]
pub(crate) struct At {
    pub(crate) record: &'static str,
    pub(crate) field: String,
}

impl At {
    pub(crate) fn new(record: &'static str, field: impl Into<String>) -> At {
        At {
            record,
            field: field.into(),
        }
    }

    pub(crate) fn child(&self, key: &str) -> At {
        At::new(
            self.record,
            if self.field.is_empty() {
                key.to_owned()
            } else {
                format!("{}.{key}", self.field)
            },
        )
    }

    pub(crate) fn item(&self, index: usize) -> At {
        At::new(self.record, format!("{}[{index}]", self.field))
    }

    pub(crate) fn invalid(&self, reason: &'static str) -> SchemaError {
        SchemaError::Invalid {
            record: self.record,
            field: self.field.clone(),
            reason,
        }
    }

    pub(crate) fn shape(&self, expected: &'static str) -> SchemaError {
        SchemaError::Shape {
            record: self.record,
            field: self.field.clone(),
            expected,
        }
    }

    pub(crate) fn unsorted(&self) -> SchemaError {
        SchemaError::Unsorted {
            record: self.record,
            field: self.field.clone(),
        }
    }

    pub(crate) fn link(&self, value: Value, kind: LinkKind) -> Result<Link, SchemaError> {
        let Value::Link(link) = value else {
            return Err(self.shape("a link"));
        };
        if !kind.admits(&link) {
            return Err(SchemaError::LinkFormat {
                record: self.record,
                field: self.field.clone(),
                link,
                expected: kind,
            });
        }
        Ok(link)
    }

    pub(crate) fn string(&self, value: Value) -> Result<String, SchemaError> {
        match value {
            Value::String(text) => Ok(text),
            _ => Err(self.shape("a string")),
        }
    }

    pub(crate) fn nonempty(&self, value: Value) -> Result<String, SchemaError> {
        let text = self.string(value)?;
        if text.is_empty() {
            return Err(self.invalid("must not be empty"));
        }
        Ok(text)
    }

    pub(crate) fn nat(&self, value: Value) -> Result<u64, SchemaError> {
        match value {
            Value::Integer(n) => u64::try_from(n).map_err(|_| self.invalid("must not be negative")),
            _ => Err(self.shape("an integer")),
        }
    }

    pub(crate) fn list(&self, value: Value) -> Result<Vec<Value>, SchemaError> {
        match value {
            Value::List(items) => Ok(items),
            _ => Err(self.shape("a list")),
        }
    }

    pub(crate) fn map(&self, value: Value) -> Result<Fields, SchemaError> {
        match value {
            Value::Map(map) => Ok(Fields {
                at: self.clone(),
                map,
            }),
            _ => Err(SchemaError::NotMap {
                record: self.record,
                field: self.field.clone(),
            }),
        }
    }

    /// A strictly ascending list, read item by item.
    pub(crate) fn sorted<T: Ord>(
        &self,
        value: Value,
        item: impl FnMut(&At, Value) -> Result<T, SchemaError>,
    ) -> Result<Vec<T>, SchemaError> {
        self.sorted_by(value, item, |last, next| last < next)
    }

    /// A list strictly ascending under `less`, read item by item.
    pub(crate) fn sorted_by<T>(
        &self,
        value: Value,
        mut item: impl FnMut(&At, Value) -> Result<T, SchemaError>,
        less: impl Fn(&T, &T) -> bool,
    ) -> Result<Vec<T>, SchemaError> {
        let mut out: Vec<T> = Vec::new();
        for (index, value) in self.list(value)?.into_iter().enumerate() {
            let next = item(&self.item(index), value)?;
            if out.last().is_some_and(|last| !less(last, &next)) {
                return Err(self.unsorted());
            }
            out.push(next);
        }
        Ok(out)
    }
}

/// A closed map being read: each getter removes its field, and [`Fields::finish`] rejects
/// whatever is left.
#[derive(Debug)]
pub(crate) struct Fields {
    at: At,
    map: BTreeMap<String, Value>,
}

impl Fields {
    /// Open a record: a map whose `$type` is exactly `ty`.
    pub(crate) fn record(
        value: Value,
        ty: &'static str,
        record: &'static str,
    ) -> Result<Fields, SchemaError> {
        let mut fields = At::new(record, "").map(value)?;
        match fields.map.remove("$type") {
            Some(Value::String(found)) if found == ty => Ok(fields),
            Some(Value::String(found)) => Err(SchemaError::WrongType {
                expected: ty,
                actual: Some(found),
            }),
            _ => Err(SchemaError::WrongType {
                expected: ty,
                actual: None,
            }),
        }
    }

    pub(crate) fn at(&self, key: &str) -> At {
        self.at.child(key)
    }

    /// The remaining keys, for maps whose keys are data.
    pub(crate) fn keys(&self) -> Vec<String> {
        self.map.keys().cloned().collect()
    }

    fn take(&mut self, key: &str) -> Result<(At, Value), SchemaError> {
        let at = self.at(key);
        match self.map.remove(key) {
            None => Err(SchemaError::Missing {
                record: at.record,
                field: at.field,
            }),
            Some(Value::Null) => Err(SchemaError::Null {
                record: at.record,
                field: at.field,
            }),
            Some(value) => Ok((at, value)),
        }
    }

    fn take_opt(&mut self, key: &str) -> Result<Option<(At, Value)>, SchemaError> {
        if self.map.contains_key(key) {
            self.take(key).map(Some)
        } else {
            Ok(None)
        }
    }

    pub(crate) fn link(&mut self, key: &str, kind: LinkKind) -> Result<Link, SchemaError> {
        let (at, value) = self.take(key)?;
        at.link(value, kind)
    }

    pub(crate) fn opt_link(
        &mut self,
        key: &str,
        kind: LinkKind,
    ) -> Result<Option<Link>, SchemaError> {
        self.take_opt(key)?
            .map(|(at, value)| at.link(value, kind))
            .transpose()
    }

    /// A set of links, ascending by link bytes.
    pub(crate) fn links(
        &mut self,
        key: &str,
        kind: LinkKind,
    ) -> Result<BTreeSet<Link>, SchemaError> {
        let (at, value) = self.take(key)?;
        Ok(at
            .sorted(value, |at, value| at.link(value, kind))?
            .into_iter()
            .collect())
    }

    pub(crate) fn string(&mut self, key: &str) -> Result<String, SchemaError> {
        let (at, value) = self.take(key)?;
        at.string(value)
    }

    pub(crate) fn nonempty(&mut self, key: &str) -> Result<String, SchemaError> {
        let (at, value) = self.take(key)?;
        at.nonempty(value)
    }

    pub(crate) fn opt_nonempty(&mut self, key: &str) -> Result<Option<String>, SchemaError> {
        self.take_opt(key)?
            .map(|(at, value)| at.nonempty(value))
            .transpose()
    }

    /// A set of strings, ascending by UTF-8 bytes.
    pub(crate) fn strings(&mut self, key: &str) -> Result<BTreeSet<String>, SchemaError> {
        let (at, value) = self.take(key)?;
        Ok(at
            .sorted(value, |at, value| at.string(value))?
            .into_iter()
            .collect())
    }

    pub(crate) fn nat(&mut self, key: &str) -> Result<u64, SchemaError> {
        let (at, value) = self.take(key)?;
        at.nat(value)
    }

    pub(crate) fn boolean(&mut self, key: &str) -> Result<bool, SchemaError> {
        match self.take(key)? {
            (_, Value::Bool(value)) => Ok(value),
            (at, _) => Err(at.shape("a boolean")),
        }
    }

    pub(crate) fn bytes<const N: usize>(&mut self, key: &str) -> Result<[u8; N], SchemaError> {
        match self.take(key)? {
            (at, Value::Bytes(bytes)) => bytes
                .as_ref()
                .try_into()
                .map_err(|_| at.invalid("has the wrong length")),
            (at, _) => Err(at.shape("bytes")),
        }
    }

    /// A field holding any value, positioned for a nested reader.
    pub(crate) fn value(&mut self, key: &str) -> Result<(At, Value), SchemaError> {
        self.take(key)
    }

    pub(crate) fn opt_value(&mut self, key: &str) -> Result<Option<(At, Value)>, SchemaError> {
        self.take_opt(key)
    }

    pub(crate) fn map(&mut self, key: &str) -> Result<Fields, SchemaError> {
        let (at, value) = self.take(key)?;
        at.map(value)
    }

    /// Reject any field no getter took.
    pub(crate) fn finish(self) -> Result<(), SchemaError> {
        match self.map.into_keys().next() {
            None => Ok(()),
            Some(key) => {
                let at = self.at.child(&key);
                Err(SchemaError::Unknown {
                    record: at.record,
                    field: at.field,
                })
            }
        }
    }
}

/// Builds a map value. The first unrepresentable field (an integer beyond `i64`) is reported by
/// [`Writer::finish`].
#[derive(Debug)]
pub(crate) struct Writer {
    record: &'static str,
    map: BTreeMap<String, Value>,
    error: Option<SchemaError>,
}

impl Writer {
    pub(crate) fn record(ty: &'static str, record: &'static str) -> Writer {
        Writer::map(record).value("$type", Value::String(ty.into()))
    }

    pub(crate) fn map(record: &'static str) -> Writer {
        Writer {
            record,
            map: BTreeMap::new(),
            error: None,
        }
    }

    pub(crate) fn value(mut self, key: &str, value: Value) -> Writer {
        self.map.insert(key.to_owned(), value);
        self
    }

    pub(crate) fn opt_value(self, key: &str, value: Option<Value>) -> Writer {
        match value {
            Some(value) => self.value(key, value),
            None => self,
        }
    }

    pub(crate) fn link(self, key: &str, link: &Link) -> Writer {
        self.value(key, Value::Link(*link))
    }

    pub(crate) fn opt_link(self, key: &str, link: Option<&Link>) -> Writer {
        self.opt_value(key, link.map(|link| Value::Link(*link)))
    }

    pub(crate) fn links<'a>(self, key: &str, links: impl IntoIterator<Item = &'a Link>) -> Writer {
        self.value(key, links_value(links))
    }

    pub(crate) fn string(self, key: &str, text: &str) -> Writer {
        self.value(key, Value::String(text.to_owned()))
    }

    pub(crate) fn opt_string(self, key: &str, text: Option<&str>) -> Writer {
        self.opt_value(key, text.map(|text| Value::String(text.to_owned())))
    }

    pub(crate) fn strings<'a>(
        self,
        key: &str,
        texts: impl IntoIterator<Item = &'a String>,
    ) -> Writer {
        self.value(key, strings_value(texts))
    }

    pub(crate) fn nat(mut self, key: &str, n: u64) -> Writer {
        match i64::try_from(n) {
            Ok(n) => self.value(key, Value::Integer(n)),
            Err(_) => {
                self.error.get_or_insert(SchemaError::Invalid {
                    record: self.record,
                    field: key.to_owned(),
                    reason: "integer exceeds the DRISL profile's i64 range",
                });
                self
            }
        }
    }

    pub(crate) fn boolean(self, key: &str, value: bool) -> Writer {
        self.value(key, Value::Bool(value))
    }

    pub(crate) fn bytes(self, key: &str, bytes: &[u8]) -> Writer {
        self.value(key, Value::Bytes(bytes.to_vec().into()))
    }

    /// A nested value built by another writer; its error, if any, becomes this writer's.
    pub(crate) fn nested(mut self, key: &str, value: Result<Value, SchemaError>) -> Writer {
        match value {
            Ok(value) => self.value(key, value),
            Err(error) => {
                self.error.get_or_insert(error);
                self
            }
        }
    }

    pub(crate) fn finish(self) -> Result<Value, SchemaError> {
        match self.error {
            Some(error) => Err(error),
            None => Ok(Value::Map(self.map)),
        }
    }
}

pub(crate) fn links_value<'a>(links: impl IntoIterator<Item = &'a Link>) -> Value {
    Value::List(links.into_iter().map(|link| Value::Link(*link)).collect())
}

pub(crate) fn strings_value<'a>(texts: impl IntoIterator<Item = &'a String>) -> Value {
    Value::List(
        texts
            .into_iter()
            .map(|text| Value::String(text.clone()))
            .collect(),
    )
}

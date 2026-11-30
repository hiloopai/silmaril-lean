//! Strict accessors for closed DASL records.

use std::collections::BTreeMap;

use covalence_lib_dasl::Value;

use crate::arena::{ArenaError, Link};

/// The map at `at`, which may hold only `allowed` keys.
pub(crate) fn closed<'a>(
    value: &'a Value,
    at: &str,
    allowed: &[&str],
) -> Result<&'a BTreeMap<String, Value>, ArenaError> {
    let Value::Map(map) = value else {
        return Err(ArenaError::Shape {
            at: at.to_owned(),
            expected: "a map",
        });
    };
    if let Some(key) = map.keys().find(|key| !allowed.contains(&key.as_str())) {
        return Err(ArenaError::UnknownField {
            at: at.to_owned(),
            field: key.clone(),
        });
    }
    Ok(map)
}

/// The required field `key` of the map at `at`.
pub(crate) fn field<'a>(
    map: &'a BTreeMap<String, Value>,
    at: &str,
    key: &'static str,
) -> Result<&'a Value, ArenaError> {
    map.get(key).ok_or_else(|| ArenaError::MissingField {
        at: at.to_owned(),
        field: key,
    })
}

pub(crate) fn list<'a>(value: &'a Value, at: &str) -> Result<&'a [Value], ArenaError> {
    match value {
        Value::List(items) => Ok(items),
        _ => Err(ArenaError::Shape {
            at: at.to_owned(),
            expected: "a list",
        }),
    }
}

pub(crate) fn string<'a>(value: &'a Value, at: &str) -> Result<&'a str, ArenaError> {
    match value {
        Value::String(text) => Ok(text),
        _ => Err(ArenaError::Shape {
            at: at.to_owned(),
            expected: "a string",
        }),
    }
}

pub(crate) fn uint(value: &Value, at: &str) -> Result<u64, ArenaError> {
    match value {
        Value::Integer(n) if *n >= 0 => Ok(*n as u64),
        _ => Err(ArenaError::Shape {
            at: at.to_owned(),
            expected: "a non-negative integer",
        }),
    }
}

pub(crate) fn link(value: &Value, at: &str) -> Result<Link, ArenaError> {
    match value {
        Value::Link(cid) => Ok(*cid),
        _ => Err(ArenaError::Shape {
            at: at.to_owned(),
            expected: "a link",
        }),
    }
}

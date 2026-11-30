//! Silmaril's fail-closed Lexicon validator over DASL values.
//!
//! A port of `Silmaril.Formats.Lexicon.validate` (`Silmaril/Formats/Lexicon/Validate.lean` at
//! the frozen source fixture), reading the catalogue from the Lexicon JSON documents rather than from their
//! generated Lean copy. An object is a map whose `$type` is exactly the definition's type name,
//! which has every required property, and whose other keys are declared properties or `meta`
//! (an object of the open metadata definition). Key order is the DRISL order, which
//! [`Value::decode`] already enforces. Integers are within i64 and at or above a declared
//! minimum; a union value must be valid for one member.

use std::{collections::BTreeMap, fs, path::Path};

use covalence_lib_dasl::Value;
use serde_json::Value as Json;

/// The definition of `meta` fields; the only open definition.
pub const METADATA: &str = "inc.compsci.covalence.defs#metadata";

#[derive(Debug, Clone)]
enum FieldType {
    Integer(Option<i64>),
    Boolean,
    String,
    Bytes,
    CidLink,
    Array(Box<FieldType>),
    Ref(String),
    Union(Vec<String>),
}

#[derive(Debug)]
struct ObjectDef {
    required: Vec<String>,
    properties: BTreeMap<String, FieldType>,
}

/// Lexicon documents by `nsid#name`.
#[derive(Debug, Default)]
pub struct Catalogue {
    defs: BTreeMap<(String, String), ObjectDef>,
}

/// A catalogue document that cannot be read.
#[derive(Debug, thiserror::Error)]
pub enum LoadError {
    /// A file or directory could not be read.
    #[error("cannot read {path}")]
    Io {
        /// The path.
        path: String,
        /// The I/O error.
        #[source]
        source: std::io::Error,
    },
    /// A document is not JSON.
    #[error("{path} is not JSON")]
    Json {
        /// The path.
        path: String,
        /// The parse error.
        #[source]
        source: serde_json::Error,
    },
    /// A document is not a Lexicon this validator understands.
    #[error("{path}: {message}")]
    Shape {
        /// The path.
        path: String,
        /// What is wrong.
        message: String,
    },
}

/// Why a value is not an object of a definition. `path` is a JSON-pointer-like location.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Invalid {
    /// The value has the wrong DASL kind.
    #[error("{path}: expected {expected}")]
    Kind {
        /// Location.
        path: String,
        /// The expected kind.
        expected: &'static str,
    },
    /// The catalogue has no such definition.
    #[error("{path}: unknown definition {reference}")]
    UnknownRef {
        /// Location.
        path: String,
        /// The reference.
        reference: String,
    },
    /// `$type` is absent or differs from the definition's type name.
    #[error("{path}: $type is not {expected}")]
    TypeName {
        /// Location.
        path: String,
        /// The required `$type`.
        expected: String,
    },
    /// A required property is absent.
    #[error("{path}: missing required property {field}")]
    Missing {
        /// Location.
        path: String,
        /// The property.
        field: String,
    },
    /// A key is neither `$type`, a declared property nor `meta`.
    #[error("{path}: undeclared key {field}")]
    Undeclared {
        /// Location.
        path: String,
        /// The key.
        field: String,
    },
    /// An integer is below its declared minimum.
    #[error("{path}: integer below {minimum}")]
    Minimum {
        /// Location.
        path: String,
        /// The minimum.
        minimum: i64,
    },
    /// A union value's `$type` names none of its members.
    #[error("{path}: no union member has this $type")]
    NoMember {
        /// Location.
        path: String,
    },
}

/// Split at the first `#`; a bare NSID names `main` (`splitRef`).
fn split_ref(reference: &str) -> (String, String) {
    match reference.split_once('#') {
        Some((nsid, name)) => (nsid.to_owned(), name.to_owned()),
        None => (reference.to_owned(), "main".to_owned()),
    }
}

/// The `$type` of an object of this definition: the NSID for `main` (`typeName`).
pub fn type_name(reference: &str) -> String {
    match split_ref(reference) {
        (nsid, name) if name == "main" => nsid,
        (nsid, name) => format!("{nsid}#{name}"),
    }
}

impl Catalogue {
    /// Read every `*.json` Lexicon document under `dir`, recursively.
    pub fn load(dir: &Path) -> Result<Catalogue, LoadError> {
        let mut catalogue = Catalogue::default();
        catalogue.load_dir(dir)?;
        Ok(catalogue)
    }

    fn load_dir(&mut self, dir: &Path) -> Result<(), LoadError> {
        let io = |source| LoadError::Io {
            path: dir.display().to_string(),
            source,
        };
        let mut entries = fs::read_dir(dir)
            .map_err(io)?
            .map(|entry| entry.map(|entry| entry.path()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(io)?;
        entries.sort();
        for path in entries {
            if path.is_dir() {
                self.load_dir(&path)?;
            } else if path
                .extension()
                .is_some_and(|extension| extension == "json")
            {
                self.load_document(&path)?;
            }
        }
        Ok(())
    }

    fn load_document(&mut self, path: &Path) -> Result<(), LoadError> {
        let name = path.display().to_string();
        let text = fs::read_to_string(path).map_err(|source| LoadError::Io {
            path: name.clone(),
            source,
        })?;
        let document: Json = serde_json::from_str(&text).map_err(|source| LoadError::Json {
            path: name.clone(),
            source,
        })?;
        let shape = |message: &str| LoadError::Shape {
            path: name.clone(),
            message: message.to_owned(),
        };
        let id = document["id"].as_str().ok_or_else(|| shape("no id"))?;
        let defs = document["defs"]
            .as_object()
            .ok_or_else(|| shape("no defs"))?;
        for (def, schema) in defs {
            let object =
                object_def(schema).map_err(|message| shape(&format!("{def}: {message}")))?;
            self.defs.insert((id.to_owned(), def.clone()), object);
        }
        Ok(())
    }

    /// Number of definitions.
    pub fn len(&self) -> usize {
        self.defs.len()
    }

    /// Whether the catalogue has no definitions.
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    fn resolve(&self, reference: &str) -> Option<&ObjectDef> {
        self.defs.get(&split_ref(reference))
    }

    /// Check that `value` is an object of the definition `reference` names (`validate`).
    pub fn validate(&self, reference: &str, value: &Value) -> Result<(), Invalid> {
        self.valid(&FieldType::Ref(reference.to_owned()), value, "")
    }

    fn valid(&self, field: &FieldType, value: &Value, path: &str) -> Result<(), Invalid> {
        let kind = |expected| Invalid::Kind {
            path: path.to_owned(),
            expected,
        };
        match (field, value) {
            (FieldType::Integer(minimum), Value::Integer(n)) => match minimum {
                Some(minimum) if n < minimum => Err(Invalid::Minimum {
                    path: path.to_owned(),
                    minimum: *minimum,
                }),
                _ => Ok(()),
            },
            (FieldType::Boolean, Value::Bool(_))
            | (FieldType::String, Value::String(_))
            | (FieldType::Bytes, Value::Bytes(_))
            | (FieldType::CidLink, Value::Link(_)) => Ok(()),
            (FieldType::Array(items), Value::List(values)) => values
                .iter()
                .enumerate()
                .try_for_each(|(at, value)| self.valid(items, value, &format!("{path}/{at}"))),
            (FieldType::Ref(reference), Value::Map(map)) => self.object(reference, map, path),
            (FieldType::Union(refs), Value::Map(map)) => {
                let member = refs.iter().find(|reference| {
                    map.get("$type") == Some(&Value::String(type_name(reference)))
                });
                match member {
                    Some(reference) => self.object(reference, map, path),
                    None => Err(Invalid::NoMember {
                        path: path.to_owned(),
                    }),
                }
            }
            (FieldType::Integer(_), _) => Err(kind("integer")),
            (FieldType::Boolean, _) => Err(kind("boolean")),
            (FieldType::String, _) => Err(kind("string")),
            (FieldType::Bytes, _) => Err(kind("bytes")),
            (FieldType::CidLink, _) => Err(kind("cid-link")),
            (FieldType::Array(_), _) => Err(kind("array")),
            (FieldType::Ref(_) | FieldType::Union(_), _) => Err(kind("object")),
        }
    }

    /// `shape` and `validEntries` of one object.
    fn object(
        &self,
        reference: &str,
        map: &BTreeMap<String, Value>,
        path: &str,
    ) -> Result<(), Invalid> {
        let def = self.resolve(reference).ok_or_else(|| Invalid::UnknownRef {
            path: path.to_owned(),
            reference: reference.to_owned(),
        })?;
        let expected = type_name(reference);
        if map.get("$type") != Some(&Value::String(expected.clone())) {
            return Err(Invalid::TypeName {
                path: path.to_owned(),
                expected,
            });
        }
        if let Some(field) = def.required.iter().find(|field| !map.contains_key(*field)) {
            return Err(Invalid::Missing {
                path: path.to_owned(),
                field: field.clone(),
            });
        }
        let open = expected == METADATA;
        for (key, value) in map {
            let at = format!("{path}/{key}");
            match def.properties.get(key) {
                _ if key == "$type" => {}
                Some(field) => self.valid(field, value, &at)?,
                None if open => {}
                None if key == "meta" => {
                    self.valid(&FieldType::Ref(METADATA.to_owned()), value, &at)?
                }
                None => {
                    return Err(Invalid::Undeclared {
                        path: path.to_owned(),
                        field: key.clone(),
                    });
                }
            }
        }
        Ok(())
    }
}

fn object_def(schema: &Json) -> Result<ObjectDef, String> {
    if schema["type"] != "object" {
        return Err("definition is not an object".into());
    }
    let required: Vec<String> = match &schema["required"] {
        Json::Null => Vec::new(),
        Json::Array(names) => names
            .iter()
            .map(|name| {
                name.as_str()
                    .map(str::to_owned)
                    .ok_or("required name is not a string")
            })
            .collect::<Result<_, _>>()?,
        _ => return Err("required is not a list".into()),
    };
    let mut properties = BTreeMap::new();
    if let Some(declared) = schema["properties"].as_object() {
        for (name, field) in declared {
            properties.insert(name.clone(), field_type(field)?);
        }
    }
    // `ObjectDef.wf`: required properties are declared and `$type` is not a property.
    if properties.contains_key("$type")
        || required.iter().any(|name| !properties.contains_key(name))
    {
        return Err("definition is not well formed".into());
    }
    Ok(ObjectDef {
        required,
        properties,
    })
}

fn field_type(schema: &Json) -> Result<FieldType, String> {
    let text = |key: &str| {
        schema[key]
            .as_str()
            .map(str::to_owned)
            .ok_or(format!("no {key}"))
    };
    Ok(match schema["type"].as_str().ok_or("field has no type")? {
        "integer" => FieldType::Integer(match &schema["minimum"] {
            Json::Null => None,
            minimum => Some(minimum.as_i64().ok_or("minimum is not an i64")?),
        }),
        "boolean" => FieldType::Boolean,
        "string" => FieldType::String,
        "bytes" => FieldType::Bytes,
        "cid-link" => FieldType::CidLink,
        "array" => FieldType::Array(Box::new(field_type(&schema["items"])?)),
        "ref" => FieldType::Ref(text("ref")?),
        "union" => FieldType::Union(
            schema["refs"]
                .as_array()
                .ok_or("union has no refs")?
                .iter()
                .map(|reference| {
                    reference
                        .as_str()
                        .map(str::to_owned)
                        .ok_or("ref is not a string")
                })
                .collect::<Result<_, _>>()?,
        ),
        other => return Err(format!("unsupported field type {other}")),
    })
}

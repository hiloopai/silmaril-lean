use std::sync::Arc;

use covalence_cas_trait::Cas;
use covalence_lib_dasl::Value;
use miette::{IntoDiagnostic, Result};

use super::{
    schema::{INDEXES, Link},
    verify,
};

fn verdict(value: &Value) -> Option<&str> {
    let Value::String(verdict) = verify::field(value, "verdict").ok()? else {
        return None;
    };
    Some(verdict)
}

pub fn run(cas: Arc<dyn Cas>, before: Link, after: Link) -> Result<()> {
    let before = verify::snapshot(cas.as_ref(), before)?;
    let after = verify::snapshot(cas.as_ref(), after)?;
    for name in INDEXES {
        let before = verify::index(&before, name, cas.clone())?;
        let after = verify::index(&after, name, cas.clone())?;
        for change in before.diff_iter(&after).into_diagnostic()? {
            let change = change.into_diagnostic()?;
            let key = std::str::from_utf8(&change.key).into_diagnostic()?;
            let (action, detail) = match (change.old, change.new) {
                (None, _) => ("added", String::new()),
                (_, None) => ("removed", String::new()),
                (Some(old), Some(new)) if name == "problems" && verdict(&old) != verdict(&new) => (
                    "changed",
                    format!(
                        " verdict {} -> {}",
                        verdict(&old).unwrap_or("(absent)"),
                        verdict(&new).unwrap_or("(absent)")
                    ),
                ),
                _ => ("changed", String::new()),
            };
            println!("{name} {action} {key}{detail}");
        }
    }
    Ok(())
}

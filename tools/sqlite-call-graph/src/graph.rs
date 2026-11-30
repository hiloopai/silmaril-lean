use crate::{va, DIGEST};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Call,
    Tail,
    Import,
    Unknown,
}

#[derive(Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Finite,
    Open,
}

#[derive(Serialize)]
pub struct Site(pub String, pub String, pub Kind, pub Mode, pub Vec<String>);

type Provenance = [&'static str; 3];
type Node = (String, String);
type Payload = (Provenance, Vec<Node>, Vec<Site>);

/// JSON spelling of the v1 DASL data-model value.
#[derive(Serialize)]
pub struct Graph(&'static str, Payload);

impl Graph {
    pub fn new(
        model: &'static str,
        scope: &'static str,
        nodes: BTreeMap<String, String>,
        mut sites: Vec<Site>,
    ) -> Self {
        sites.sort_by(|a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)));
        for site in &mut sites {
            site.4.sort();
            site.4.dedup();
        }
        Self(
            "silmaril/call-graph/v1",
            ([DIGEST, model, scope], nodes.into_iter().collect(), sites),
        )
    }

    pub fn validate(&self) -> crate::Result<()> {
        let (_, nodes, sites) = &self.1;
        let ids: BTreeSet<_> = nodes.iter().map(|(id, _)| id).collect();
        if ids.len() != nodes.len() {
            return Err("duplicate graph node".into());
        }
        let mut keys = BTreeSet::new();
        for Site(caller, id, _, _, targets) in sites {
            if !keys.insert((caller, id)) {
                return Err(format!("duplicate graph site: {caller}/{id}").into());
            }
            if !ids.contains(caller) || targets.iter().any(|target| !ids.contains(target)) {
                return Err(format!("missing graph node at {caller}/{id}").into());
            }
        }
        Ok(())
    }

    /// Check one event already selected by a scope, independently of node discovery.
    pub fn contains(&self, caller: &str, id: &str, kind: Kind, target: &str) -> bool {
        let sites = &self.1 .2;
        let Ok(index) =
            sites.binary_search_by_key(&(caller, id), |site| (site.0.as_str(), site.1.as_str()))
        else {
            return false;
        };
        let Site(_, _, site_kind, mode, targets) = &sites[index];
        kind == *site_kind && (matches!(mode, Mode::Open) || targets.iter().any(|t| t == target))
    }
}

pub fn va_id(address: u64) -> String {
    format!("va:{}", va(address))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_site_and_open_site_are_distinct() {
        let graph = Graph::new(
            "model",
            "scope",
            BTreeMap::from([
                ("caller".into(), "caller".into()),
                ("hint".into(), "hint".into()),
            ]),
            vec![Site(
                "caller".into(),
                "1".into(),
                Kind::Call,
                Mode::Open,
                vec!["hint".into()],
            )],
        );
        graph.validate().unwrap();
        assert!(graph.contains("caller", "1", Kind::Call, "unlisted target"));
        assert!(!graph.contains("caller", "2", Kind::Call, "hint"));
        assert!(!graph.contains("other caller", "1", Kind::Call, "hint"));
        assert!(!graph.contains("caller", "1", Kind::Tail, "hint"));
    }
}

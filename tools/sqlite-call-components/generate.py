#!/usr/bin/env python3
"""Generate SQLite candidate components and boundary diagnostics from call-graph v1."""

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import tempfile

from sqlite_profile import HIERARCHY, SLICES, import_effect, matching_leaves


GRAPH_SCHEMA = "silmaril/call-graph/v1"
COMPONENT_SCHEMA = "silmaril/call-component/v1"
SITE_KINDS = {"call", "tail", "import", "unknown"}
TARGET_MODES = {"finite", "open"}
EXTERNAL_KINDS = {"plt", "external"}


def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def digest(value):
    return hashlib.sha256(compact(value)).hexdigest()


def read_json(path):
    def unique_fields(fields):
        result = {}
        for key, value in fields:
            if key in result:
                raise ValueError(f"duplicate JSON field {key!r}")
            result[key] = value
        return result

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)


def array(value, context, length=None):
    if not isinstance(value, list) or (length is not None and len(value) != length):
        raise ValueError(f"{context}: expected an array" + (f" of length {length}" if length else ""))
    return value


def string(value, context, *, allow_empty=False):
    if not isinstance(value, str) or (not value and not allow_empty):
        raise ValueError(f"{context}: expected {'a' if allow_empty else 'a nonempty'} string")
    # JSON escapes can smuggle unpaired surrogates into otherwise valid UTF-8 files.
    value.encode("utf-8")
    return value


@dataclass(frozen=True, order=True)
class Site:
    caller: str
    id: str
    kind: str
    mode: str
    targets: tuple[str, ...]


@dataclass(frozen=True)
class Graph:
    id: str
    identity: tuple[str, str, str]
    labels: dict[str, str]
    sites: tuple[Site, ...]


def canonical_graph_value(identity, labels, sites):
    return [GRAPH_SCHEMA, [identity, sorted(labels.items()),
                         [[s.caller, s.id, s.kind, s.mode, s.targets] for s in sorted(sites)]]]


def load_graph(value):
    schema, payload = array(value, "graph", 2)
    if schema != GRAPH_SCHEMA:
        raise ValueError(f"expected graph schema {GRAPH_SCHEMA!r}")
    identity, nodes, sites = array(payload, "graph payload", 3)
    sha, model, scope = (string(field, "graph identity", allow_empty=True)
                         for field in array(identity, "identity", 3))
    if not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise ValueError("artifact SHA-256 must be 64 lowercase hex characters")
    labels = {}
    for row in array(nodes, "nodes"):
        node, label = array(row, "node row", 2)
        node = string(node, "node ID", allow_empty=True)
        if node in labels:
            raise ValueError(f"duplicate node ID {node!r}")
        labels[node] = string(label, "node label", allow_empty=True)
    graph_sites = {}
    for row in array(sites, "sites"):
        caller, site, kind, mode, targets = array(row, "site row", 5)
        caller = string(caller, "caller ID", allow_empty=True)
        site = string(site, "site ID", allow_empty=True)
        context = f"site {(caller, site)!r}"
        if caller not in labels:
            raise ValueError(f"{context}: undeclared caller")
        if (caller, site) in graph_sites:
            raise ValueError(f"duplicate {context}")
        if string(kind, context) not in SITE_KINDS or string(mode, context) not in TARGET_MODES:
            raise ValueError(f"{context}: unexpected site kind or target mode")
        targets = tuple(sorted(string(target, context, allow_empty=True)
                               for target in array(targets, context)))
        if len(set(targets)) != len(targets) or set(targets) - labels.keys():
            raise ValueError(f"{context}: duplicate or undeclared target")
        graph_sites[caller, site] = Site(caller, site, kind, mode, targets)
    sorted_sites = tuple(sorted(graph_sites.values()))
    canonical = canonical_graph_value((sha, model, scope), labels, sorted_sites)
    return Graph(f"sha256:{digest(canonical)}", (sha, model, scope), labels, sorted_sites)


@dataclass(frozen=True)
class Evidence:
    apis: dict[str, str]
    external: dict[str, str]
    instructions: dict[str, int]
    provenance: str
    api_entries_supplied: bool


def load_evidence(graph, value):
    if not isinstance(value, dict) or set(value) - {
        "graphId", "apiEntries", "externalTargets", "instructionCounts", "provenance"
    }:
        raise ValueError("expected a graph evidence object with known fields")
    if value.get("graphId") != graph.id:
        raise ValueError(f"evidence graphId differs from {graph.id}")
    apis = {}
    for row in array(value.get("apiEntries", []), "API entries"):
        name, node = array(row, "API entry", 2)
        name = string(name, "API name")
        node = string(node, "API node", allow_empty=True)
        if name in apis or node not in graph.labels:
            raise ValueError(f"duplicate API name or undeclared API node in {row!r}")
        apis[name] = node
    external = {}
    for row in array(value.get("externalTargets", []), "external targets"):
        node, kind = array(row, "external target", 2)
        node = string(node, "external node", allow_empty=True)
        kind = string(kind, "external kind")
        if kind not in EXTERNAL_KINDS or node in external or node not in graph.labels:
            raise ValueError(f"unsupported kind, duplicate or undeclared external target in {row!r}")
        external[node] = kind
    if external.keys() & set(apis.values()):
        raise ValueError("API entries must point to owned nodes")
    instructions = {}
    for row in array(value.get("instructionCounts", []), "instruction counts"):
        node, count = array(row, "instruction count", 2)
        node = string(node, "instruction count node", allow_empty=True)
        if (node not in graph.labels or node in external or node in instructions
                or type(count) is not int or count < 0):
            raise ValueError(f"invalid instruction count in {row!r}")
        instructions[node] = count
    provenance = string(value.get("provenance", ""), "provenance", allow_empty=True)
    return Evidence(apis, external, instructions, provenance, "apiEntries" in value)


def ownership(graph, evidence):
    members = {component: set() for component in HIERARCHY}
    owners = {}
    unclassified = {}
    for node in sorted(graph.labels.keys() - evidence.external.keys()):
        matches = matching_leaves(graph.labels[node])
        owner = matches[0] if len(matches) == 1 else "unclassified"
        owners[node] = owner
        if owner == "unclassified":
            unclassified[node] = matches
        component = owner
        while component:
            members[component].add(node)
            component = HIERARCHY[component]

    for parent in HIERARCHY:
        children = [nodes for child, nodes in members.items() if HIERARCHY[child] == parent]
        if children and (set.union(*children) != members[parent]
                         or sum(map(len, children)) != len(members[parent])):
            raise ValueError(f"ownership children fail to partition {parent!r}")
    if members["sqlite"] | evidence.external.keys() != graph.labels.keys():
        raise ValueError("ownership and external targets fail to cover graph nodes")
    return members, owners, unclassified


def port_name(role, *identity):
    return f"{role}/{digest(identity)}"


def target_kind(evidence, site, target):
    return evidence.external.get(target, "untyped-import" if site.kind == "import" else "function")


def check_boundary(graph, members, entries, incoming, outgoing, open_ingress, evidence):
    """Check exact endpoint and site coverage independently of the named rows."""
    listed = {(s.caller, s.id, t) for s in graph.sites for t in s.targets}
    open_sites = {(s.caller, s.id) for s in graph.sites if s.mode == "open"}
    expected_in = {(target, caller, site) for caller, site, target in listed
                   if caller not in members and target in members}
    expected_out = {(caller, site, target) for caller, site, target in listed
                    if caller in members and target not in members}
    expected_open_in = {(caller, site) for caller, site in open_sites
                        if members and caller not in members}
    expected_out.update((caller, site, None) for caller, site in open_sites if caller in members)
    names = [row[0] for rows in (entries, incoming, outgoing, open_ingress) for row in rows]
    if len(names) != len(set(names)):
        raise ValueError("duplicate port name")
    expected_apis = {(f"api/{name}", node, None, None) for name, node in evidence.apis.items()
                     if node in members}
    checks = (
        (entries, set(map(tuple, entries)), expected_apis),
        (incoming, {tuple(row[1:]) for row in incoming}, expected_in),
        (outgoing, {tuple(row[1:]) for row in outgoing}, expected_out),
        (open_ingress, {tuple(row[1:]) for row in open_ingress}, expected_open_in),
    )
    if any(actual != expected or len(rows) != len(actual) for rows, actual, expected in checks):
        raise ValueError("component boundary does not cover its graph cut exactly")


def component_view(graph, evidence, component, parent, members, *, slice_sources=()):
    entries = [[f"api/{name}", node, None, None] for name, node in sorted(evidence.apis.items())
               if node in members]
    incoming, outgoing, open_ingress = [], [], []
    local_imports = []
    obligations = {}
    listed_cuts = Counter()
    outbound_open_count = 0
    effect_families = set()
    external_import_sites = set()
    for site in graph.sites:
        key = (site.caller, site.id)
        caller_inside = site.caller in members
        for target in site.targets:
            target_inside = target in members
            if target_inside and not caller_inside:
                incoming.append([port_name("export", *key, target), target, *key])
                listed_cuts[f"{site.mode}Incoming"] += 1
            if caller_inside and target_inside and site.kind == "import":
                local_imports.append([port_name("import", *key, target), *key, target])
            if caller_inside and not target_inside:
                name = port_name("import", *key, target)
                outgoing.append([name, *key, target])
                kind = target_kind(evidence, site, target)
                obligations[name] = {"targetKind": kind, "targetLabel": graph.labels[target],
                                     "siteKind": site.kind, "mode": site.mode}
                listed_cuts[f"{site.mode}Outgoing"] += 1
                if kind != "function":
                    effect_families.add(import_effect(graph.labels[target]))
                    external_import_sites.add(key)
        if site.mode == "open":
            if caller_inside:
                name = port_name("open-egress", *key)
                outgoing.append([name, *key, None])
                obligations[name] = {"targetKind": "unknown", "targetLabel": "",
                                     "siteKind": site.kind, "mode": site.mode}
                outbound_open_count += 1
            elif members:
                open_ingress.append([port_name("open-ingress", *key), *key])

    check_boundary(graph, members, entries, incoming, outgoing, open_ingress, evidence)
    measured = evidence.instructions.keys() & members
    metrics = {
        "memberCount": len(members),
        "declaredApiEntries": len(entries),
        "finiteIncoming": listed_cuts["finiteIncoming"],
        "finiteOutgoing": listed_cuts["finiteOutgoing"],
        "openListedIncoming": listed_cuts["openIncoming"],
        "openListedOutgoing": listed_cuts["openOutgoing"],
        "knownOutboundObligations": len(outgoing) - outbound_open_count,
        "openOutboundSites": outbound_open_count,
        "possibleOpenIngressSites": len(open_ingress),
        "externalImportSites": len(external_import_sites),
        "importEffectFamilies": sorted(effect_families),
        "measuredInstructions": sum(evidence.instructions[node] for node in measured),
        "nodesWithoutInstructionCounts": len(members - measured),
    }
    if not members:
        boundary = "empty"
    elif outbound_open_count or open_ingress:
        boundary = "open"
    elif entries or incoming or outgoing:
        boundary = "listed-interface"
    else:
        boundary = "no-recorded-interface"
    value = [COMPONENT_SCHEMA, [graph.id, component, parent or None, sorted(members),
                                sorted(entries + incoming), sorted(outgoing)]]
    report = {
        "viewKind": "overlapping-slice" if slice_sources else "ownership-hierarchy",
        "parentId": parent or None,
        "sliceSources": slice_sources,
        "boundaryInGraph": boundary,
        "metrics": metrics,
        "apiEntries": entries,
        "observedIncomingPorts": sorted(incoming),
        "openIngress": sorted(open_ingress),
        "outboundObligations": obligations,
        "localImportObligations": sorted(local_imports),
    }
    return value, report


def rank_key(item):
    component, report = item
    metrics = report["metrics"]
    return (
        report["boundaryInGraph"] == "open",
        metrics["openOutboundSites"],
        metrics["possibleOpenIngressSites"],
        metrics["knownOutboundObligations"],
        len(metrics["importEffectFamilies"]),
        metrics["externalImportSites"],
        metrics["nodesWithoutInstructionCounts"],
        metrics["measuredInstructions"],
        metrics["memberCount"],
        component,
    )


def generate(graph, evidence, with_slices):
    members, owners, unclassified = ownership(graph, evidence)
    views = {component: component_view(graph, evidence, component, parent, members[component])
             for component, parent in HIERARCHY.items()}
    if with_slices:
        for component, sources in SLICES.items():
            nodes = set.union(*(members[source] for source in sources))
            views[component] = component_view(graph, evidence, component, "", nodes,
                                              slice_sources=sources)

    reports = {component: result[1] for component, result in views.items()}
    ranked = (item for item in reports.items() if item[1]["metrics"]["memberCount"])
    artifact, model, scope = graph.identity
    report = {
        "graphId": graph.id,
        "artifactSha256": artifact,
        "modelId": model,
        "scopeId": scope,
        "evidenceProvenance": evidence.provenance,
        "apiEvidenceSupplied": evidence.api_entries_supplied,
        "outOfModelIngress": "unassessed",
        "outOfModelEgress": "unassessed",
        "coverage": {
            "graphNodes": len(graph.labels),
            "ownedNodes": len(owners),
            "externalTargets": evidence.external,
            "unclassifiedNodes": unclassified,
            "sitesByKindAndMode": dict(sorted(Counter(
                f"{s.kind}/{s.mode}" for s in graph.sites).items())),
            "emptyFiniteSites": [[s.caller, s.id] for s in graph.sites
                                 if s.mode == "finite" and not s.targets],
            "outsideOwnershipCallers": sorted({s.caller for s in graph.sites} - owners.keys()),
            "finiteAndListedCutsVerified": True,
        },
        "ownerByNode": owners,
        "candidateRank": [component for component, _ in sorted(ranked, key=rank_key)],
        "components": reports,
    }
    return {component: result[0] for component, result in views.items()}, report


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False, sort_keys=True) + "\n",
                    encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, help="call-graph v1 DASL value JSON")
    parser.add_argument("--evidence", type=Path, help="optional graph-bound API and instruction evidence")
    parser.add_argument("--with-slices", action="store_true", help="include overlapping architecture slices")
    output = parser.add_mutually_exclusive_group(required=True)
    output.add_argument("--output", type=Path, help="create this directory for component values and report")
    output.add_argument("--graph-id", action="store_true", help="print the canonical input graph ID")
    args = parser.parse_args()
    try:
        graph = load_graph(read_json(args.graph))
        if args.graph_id:
            print(graph.id)
            return
        evidence = load_evidence(graph, read_json(args.evidence) if args.evidence else {"graphId": graph.id})
        values, report = generate(graph, evidence, args.with_slices)
        if args.output.exists():
            raise ValueError(f"output directory already exists: {args.output}")
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
            staged = Path(tmp) / "components"
            staged.mkdir()
            for component, value in values.items():
                write_json(staged / f"{component}.value.json", value)
            write_json(staged / "report.json", report)
            staged.rename(args.output)
        print(f"{graph.id}  {len(values)} views  {args.output}")
    except (OSError, ValueError, RecursionError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

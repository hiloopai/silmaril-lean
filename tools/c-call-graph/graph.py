"""Project an inventory into DASL value JSON and evidence for the same coordinates."""

from collections import Counter, defaultdict
from dataclasses import asdict

from model import CallPolicy, EffectSummary, FunctionFilter, Inventory, identity

SCHEMA = "silmaril/call-graph/v1"
EVIDENCE = "silmaril/c-source-call-evidence/v1"


def classify(function, selected):
    if function.id in selected:
        return "selected"
    return "excluded-definition" if function.definition else "declaration-only"


def export(inventory: Inventory, capture: dict, accept: FunctionFilter,
           policy: CallPolicy, effects: EffectSummary, config: dict):
    functions = inventory.functions
    selected = {key for key, f in functions.items() if f.definition and accept(f)}
    nodes = set(selected)
    graph_sites = []
    evidence_sites = []
    omitted_ingress = []
    omitted_open = []
    calls_by_function = defaultdict(list)
    for call in sorted(inventory.calls, key=lambda c: (c.caller, c.id)):
        if call.caller not in selected:
            if call.target in selected:
                # Retain this observed crossing in evidence. Its caller is outside graph scope.
                omitted_ingress.append({"port": port("excluded-ingress", call.caller, call.id,
                                                     call.target), **asdict(call)})
            elif call.target is None:
                omitted_open.append({"port": port("excluded-open-ingress", call.caller, call.id),
                                     **asdict(call)})
            continue
        calls_by_function[call.caller].append(call)
        role = "indirect"
        if call.target is not None:
            nodes.add(call.target)
            role = classify(functions[call.target], selected)
        kind, mode = policy(call, role)
        if mode == "finite" and role != "selected":
            raise ValueError(f"finite policy at nonlocal or indirect site: {call.id}")
        graph_sites.append([call.caller, call.id, kind, mode, [call.target] if call.target else []])
        evidence_sites.append({**asdict(call), "role": role, "kind": kind, "mode": mode})

    compiler = capture["compiler"]
    parser_config = [compiler["target"], compiler["standard"], compiler["parserArguments"]]
    model_id = identity([inventory.parser, parser_config, config["edges"]])
    scope_id = identity([config["scope"], sorted(selected)])
    graph = [SCHEMA, [
        [capture["preprocessedSha256"], model_id, scope_id],
        [[key, functions[key].symbol] for key in sorted(nodes)],
        graph_sites,
    ]]
    graph_id = identity(graph)
    api_entries = sorted([f.symbol, key] for key, f in functions.items()
                         if key in selected and f.linkage == "external")
    external_targets = [[key, "external"] for key in sorted(nodes - selected)]
    component_evidence = {
        "graphId": graph_id,
        "apiEntries": api_entries,
        "externalTargets": external_targets,
        "provenance": "Clang C source syntax and linkage of one captured preprocessed TU",
    }
    evidence = {
        "schema": EVIDENCE,
        "graphId": graph_id,
        "captureId": identity(capture),
        "model": inventory.parser,
        "config": config,
        "capture": capture,
        "functions": [
            {**asdict(f), "role": classify(f, selected), "inGraph": key in nodes,
             "effects": effects(f, calls_by_function[key], inventory) if key in selected else None}
            for key, f in sorted(functions.items())
        ],
        "sites": evidence_sites,
        "excludedIngress": omitted_ingress,
        "excludedCallerSites": sum(call.caller not in selected for call in inventory.calls),
        "excludedOpenIngress": omitted_open,
        "diagnostics": inventory.diagnostics,
    }
    return graph, evidence, component_evidence


def port(role, *coordinates):
    return f"{role}/{identity(coordinates).removeprefix('sha256:')}"


def summary(graph, evidence, cuts):
    _, (_, nodes, sites) = graph
    return {
        "graphId": evidence["graphId"],
        "preprocessedSha256": graph[1][0][0],
        "definitions": sum(f["role"] == "selected" for f in evidence["functions"]),
        "excludedDefinitions": sum(f["role"] == "excluded-definition"
                                   for f in evidence["functions"]),
        "nodes": len(nodes),
        "sites": len(sites),
        "targetModes": dict(sorted(Counter(row[3] for row in sites).items())),
        "siteRoles": dict(sorted(Counter(row["role"] for row in evidence["sites"]).items())),
        "excludedCallerSites": evidence["excludedCallerSites"],
        "diagnostics": len(evidence["diagnostics"]),
        "cuts": {
            name: {"members": len(cut["members"]), "ports": len(cut["ports"]),
                   "openIngressSites": len(cut["openIngress"]),
                   "excludedIngressSites": len(cut["excludedIngress"])}
            for name, cut in cuts["cuts"].items()
        },
    }

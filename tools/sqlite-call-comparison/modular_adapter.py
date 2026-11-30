"""Consume the modular C exporter's DASL value and coordinate sidecar."""

import hashlib
import json


def identity(value):
    encoded = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def adapt(graph, evidence, capture, source_sha256, source_line_count, tu_id, component):
    tag, ([artifact, _, _], nodes, sites) = graph
    if (tag != "silmaril/call-graph/v1"
            or evidence["schema"] != "silmaril/c-source-call-evidence/v1"
            or evidence["graphId"] != identity(graph)
            or evidence["capture"] != capture
            or evidence["captureId"] != identity(capture)
            or capture["preprocessedSha256"] != artifact):
        raise ValueError("C export graph, evidence and capture identity disagree")
    main = capture["source"]
    if main != "sqlite3.c" or capture["inputs"][main] != source_sha256:
        raise ValueError("C capture main source differs from the build source")

    def logical(location):
        line_marker = location["source"] if location else None
        if line_marker and line_marker["path"] == main and 1 <= line_marker["line"] <= source_line_count:
            return {"file": main, "line": line_marker["line"], "column": None}
        return None

    by_id = {row["id"]: row for row in evidence["functions"]}
    site_by_key = {(row["caller"], row["id"]): row for row in evidence["sites"]}
    labels = dict(nodes)
    site_keys = [tuple(row[:2]) for row in sites]
    if (len(by_id) != len(evidence["functions"]) or list(labels) != sorted(set(labels))
            or len(labels) != len(nodes) or len(site_by_key) != len(evidence["sites"])
            or site_keys != sorted(site_by_key)
            or set(labels) != {row["id"] for row in by_id.values() if row["inGraph"]}):
        raise ValueError("C export contains inconsistent node or site coordinates")

    functions = {}
    for key, label in nodes:
        row = by_id[key]
        if label != row["symbol"]:
            raise ValueError(f"C graph and sidecar disagree on {key}")
        if row["role"] != "selected":
            continue
        location = row["location"]
        functions[key] = {
            "id": f"{tu_id}/{key}",
            "source_graph_node_id": key,
            "name": row["symbol"],
            "link_name": row["link_name"],
            "linkage": row["linkage"],
            "definition": logical(location),
            "preprocessed_location": location,
            "definition_spelling": None,
            "section": location.get("section") if location else None,
            "component": component(label),
        }

    calls = []
    for caller, site, kind, mode, target_hints in sites:
        row = site_by_key[caller, site]
        target = row["target"]
        if (row["kind"] != kind or row["mode"] != mode or caller not in functions
                or (target is not None and target not in labels)
                or target_hints != ([target] if target is not None else [])):
            raise ValueError(f"C export has inconsistent site policy at {caller}/{site}")
        role = row["role"]
        if role == "selected" and target in functions:
            classification = "in-unit-direct"
        elif role == "indirect" and target is None:
            classification = "unresolved-indirect"
        elif role == "excluded-definition":
            classification = "other-definition"
        elif role == "declaration-only":
            name = by_id[target]["symbol"]
            classification = ("compiler-intrinsic" if name.startswith(("__builtin_", "__sync_", "__atomic_"))
                              else "declaration-only")
        else:
            raise ValueError(f"unexpected C export site role at {caller}/{site}: {role}")
        calls.append({
            "id": [functions[caller]["id"], site],
            "source_graph_site_key": [caller, site],
            "source_graph_target_hint": target,
            "syntax_graph_target_mode": mode,
            "kind": classification,
            "expression_kind": row["designator"],
            "reference": row["reference"],
            "target": functions[target]["id"] if classification == "in-unit-direct" else None,
            "expansion": None,
            "spelling": None,
            "preprocessed_location": row["location"],
            "logical_location": logical(row["location"]),
            "macro_expansions_at_point": [],
        })
    return list(functions.values()), calls

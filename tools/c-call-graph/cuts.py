"""Select independent graph views and expose named crossing ports."""

import json
import re
from collections import defaultdict
from pathlib import Path

from graph import port
from model import identity


def load_presets(path):
    value = json.loads(Path(path).read_bytes())
    if not isinstance(value, dict):
        raise ValueError("presets must be an object of named cuts")
    for name, rules in value.items():
        if not isinstance(rules, dict) or not rules:
            raise ValueError(f"{name}: expected a nonempty selector object")
        for key, expected in rules.items():
            if key in {"symbol", "source", "section", "linkage", "observed", "hypothesis"}:
                re.compile(expected)
            elif key != "minFanOut" or type(expected) is not int or expected < 0:
                raise ValueError(f"{name}: invalid selector {key}")
    return value


def select(rules, function, fan_out):
    loc = function["location"] or {}
    effects = function["effects"]
    fields = {
        "symbol": [function["symbol"]],
        "source": [(loc.get("source") or {}).get("path", "")],
        "section": [loc.get("section", "")],
        "linkage": [function["linkage"]],
        "observed": list(effects["observed"]),
        "hypothesis": [h["effect"] for h in effects["hypotheses"]],
    }
    return all(
        fan_out >= expected if key == "minFanOut"
        else any(re.fullmatch(expected, value) for value in fields[key])
        for key, expected in rules.items()
    )


def make_cuts(graph, evidence, component_evidence, presets):
    _, (_, _, sites) = graph
    known_targets = defaultdict(set)
    for caller, _, _, _, targets in sites:
        known_targets[caller].update(targets)
    selected = [function for function in evidence["functions"] if function["role"] == "selected"]
    members = {"scope": {f["id"] for f in selected}}
    for name, rules in sorted(presets.items()):
        if name == "scope":
            raise ValueError("scope is reserved for the complete selected scope")
        members[name] = {f["id"] for f in selected
                         if select(rules, f, len(known_targets[f["id"]]))}

    def make_cut(inside):
        ports = [
            {"name": f"api/{name}", "role": "api", "target": target}
            for name, target in component_evidence["apiEntries"] if target in inside
        ]
        open_ingress = []
        for caller, site, kind, mode, targets in sites:
            local_caller = caller in inside
            for target in targets:
                if local_caller != (target in inside):
                    role = "import" if local_caller else "export"
                    ports.append({"name": port(role, caller, site, target), "role": role,
                                  "caller": caller, "siteId": site, "target": target,
                                  "kind": kind, "mode": mode})
            if mode == "open" and local_caller:
                ports.append({"name": port("open-egress", caller, site), "role": "open-egress",
                              "caller": caller, "siteId": site, "target": None})
            if mode == "open" and not local_caller and inside:
                open_ingress.append({"name": port("open-ingress", caller, site),
                                     "caller": caller, "siteId": site})
        return {
            "members": sorted(inside),
            "ports": sorted(ports, key=lambda row: row["name"]),
            "openIngress": open_ingress,
            "excludedIngress": [row["port"] for row in evidence["excludedIngress"]
                                if row["target"] in inside],
            "excludedOpenIngress": [row["port"] for row in evidence["excludedOpenIngress"]]
                                   if inside else [],
        }

    return {"graphId": evidence["graphId"], "presetId": identity(presets),
            "cuts": {name: make_cut(inside) for name, inside in members.items()}}

#!/usr/bin/env python3
"""Prepare checked companion inputs for the original SQLite component wire files."""

import argparse
import copy
from pathlib import Path

from generate import canonical_graph_value, compact, digest, load_graph, read_json, write_json


INGRESS_SCHEMA = "silmaril/call-component/open-ingress/v1"
FIXTURE = Path(__file__).resolve().parents[1] / "sqlite-call-components/fixtures/graph.value.json"


def write_compact(path, value):
    path.write_bytes(compact(value))


def prepare_suite(source, output, graph_input, mode):
    output.mkdir()
    graph = load_graph(read_json(graph_input))
    canonical = canonical_graph_value(graph.identity, graph.labels, graph.sites)
    write_compact(output / "graph.canonical.json", canonical)
    report = read_json(source / "report.json")
    if report["graphId"] != graph.id:
        raise ValueError(f"{source}: report graph ID differs from the input graph")
    sites = {(s.caller, s.id): s for s in graph.sites}
    cases = []
    measurements = {}
    for name, row in sorted(report["components"].items()):
        value_path = source / f"{name}.value.json"
        wire_path = value_path.with_suffix(".dasl")
        companion_path = output / f"{name}.ingress.json"
        wildcard_rows = row["openIngress"]
        write_compact(companion_path, [INGRESS_SCHEMA, [report["graphId"], name, wildcard_rows]])
        if mode == "finite":
            cases.append([name, "direct", "legacy", str(value_path), str(wire_path), None, "accepted"])
        else:
            decoder = "compare" if mode == "inventory" and name != "varint" else "direct"
            cases.append([name, decoder, "compact", str(value_path), str(wire_path),
                          str(companion_path), "accepted"])

        members, exports = read_json(value_path)[1][3:5]
        listed = len({(caller, site, target) for _, target, caller, site in exports
                      if caller is not None and sites[caller, site].mode == "open"})
        if any(sites[caller, site].mode != "open" for _, caller, site in wildcard_rows):
            raise ValueError(f"{name}: unexpected non-open site in source report")
        measurements[name] = {
            "members": len(members),
            "componentWireBytes": wire_path.stat().st_size,
            "companionJsonBytes": companion_path.stat().st_size,
            "wildcardSites": len(wildcard_rows),
            "additionalLegacyRows": len(members) * len(wildcard_rows) - listed,
        }
    return canonical, cases, measurements


def add_mixed_negatives(source, output, cases):
    name = "varint"
    value = source / f"{name}.value.json"
    wire = value.with_suffix(".dasl")
    sidecar = read_json(output / f"{name}.ingress.json")

    cases.append(["original v1 lacks unlisted ingress", "direct", "legacy",
                  str(value), str(wire), None, "cut rejected"])
    legacy = read_json(value)
    members, exports = legacy[1][3:5]
    exact = {tuple(entry[1:]) for entry in exports}
    for _, caller, site in sidecar[1][2]:
        for member in members:
            triple = (member, caller, site)
            if triple not in exact:
                exports.append([f"expanded/{digest(triple)}", *triple])
    extra_value = output / "expanded.value.json"
    write_json(extra_value, legacy)
    cases.append(["expanded v1 through original checker", "direct", "legacy", str(extra_value),
                  str(extra_value.with_suffix(".dasl")), None, "accepted"])

    missing = copy.deepcopy(sidecar)
    missing[1][2].pop()
    wrong = copy.deepcopy(sidecar)
    wrong[1][2].append(["extra-finite", "vm", "enter"])
    repeated = copy.deepcopy(sidecar)
    repeated[1][2].append(["repeated-key", *repeated[1][2][0][1:]])
    wrong_component = copy.deepcopy(sidecar)
    wrong_component[1][1] = "other-view"
    for label, document in (("missing wildcard", missing), ("wildcard at finite site", wrong),
                            ("duplicate wildcard site", repeated),
                            ("wrong companion component ID", wrong_component)):
        path = output / f"{label.replace(' ', '-')}.ingress.json"
        write_compact(path, document)
        cases.append([label, "direct", "compact", str(value), str(wire), str(path), "cut rejected"])

    missing_exact = read_json(value)
    missing_exact[1][4] = [r for r in missing_exact[1][4] if r[2:] != ["parse", "dispatch"]]
    exact_path = output / "missing-exact.value.json"
    write_json(exact_path, missing_exact)
    cases.append(["missing listed port at open site", "direct", "compact", str(exact_path),
                  str(exact_path.with_suffix(".dasl")), str(output / f"{name}.ingress.json"),
                  "cut rejected"])

    mutated_wire = output / "tampered.dasl"
    data = wire.read_bytes()
    mutated_wire.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
    cases.append(["tampered component bytes", "compare", "compact", str(value), str(mutated_wire),
                  str(output / f"{name}.ingress.json"), "wire rejected"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("replay", type=Path, help="completed #5498 replay with wire enabled")
    parser.add_argument("output", type=Path, help="new directory for the checker inputs")
    args = parser.parse_args()
    source, output = args.replay.resolve(), args.output.resolve()
    output.mkdir()
    report = {}
    for name, graph_input, mode in (
        ("fixture", FIXTURE, "fixture"),
        ("one-byte-varint", source / "elf-export/one-byte-varint.json", "finite"),
        ("inventory", source / "elf-export/inventory.json", "inventory"),
    ):
        suite = output / name
        canonical, cases, report[name] = prepare_suite(source / name, suite, graph_input, mode)
        if mode == "fixture":
            add_mixed_negatives(source / name, suite, cases)
            # A changed display label survives the same projection but gives a different graph ID.
            label_edit = copy.deepcopy(canonical)
            labels = label_edit[1][1]
            labels[0] = (labels[0][0], 'different label\tβ\f\b\x01\\"')
            write_compact(suite / "changed-label.graph.json", label_edit)
            job = cases[0].copy()
            job[0], job[-1] = "changed graph label and same cut", "cut rejected"
            write_compact(suite / "changed-label.plan.json", [job])
        write_compact(suite / "plan.json", cases)
    write_json(output / "measurements.json", report)


if __name__ == "__main__":
    main()

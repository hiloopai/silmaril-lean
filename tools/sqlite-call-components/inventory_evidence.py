#!/usr/bin/env python3
"""Attach SQLite ELF exporter inventory evidence to a component-generator input."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

from generate import load_evidence, load_graph, read_json, write_json


MODEL = "x86-64-linux-sysv-elf-decoded-candidates/v1"
DYNAMIC_FUNCTION = re.compile(
    r"\s*\d+:\s+([0-9a-f]+)\s+\d+\s+FUNC\s+(?:GLOBAL|WEAK)\s+"
    r"(?:DEFAULT|PROTECTED)\s+\d+\s+(sqlite3_\S+)"
)


def file_sha256(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def inventory_evidence(graph, report, elf):
    identity = tuple(report[field] for field in ("artifact_sha256", "model_id", "scope_id"))
    if graph.identity != identity or identity[1] != MODEL:
        raise ValueError("inventory sidecar identity differs from the SQLite inventory graph")
    if file_sha256(elf) != identity[0]:
        raise ValueError("ELF SHA-256 differs from inventory")
    regions = set()
    external, counts = [], []
    for region in report["regions"]:
        node = region["node"]
        is_plt = region["section"] in {".plt", ".plt.got", ".plt.sec"}
        prefix = "plt:" if is_plt else "va:"
        if node != prefix + region["start"] or node not in graph.labels or node in regions:
            raise ValueError(f"invalid inventory region {node!r}")
        regions.add(node)
        if is_plt:
            external.append([node, "plt"])
        else:
            counts.append([node, region["instructions"]])
    # Region IDs and dynamic relocation IDs are defined by the exporter model.
    # A defined, preemptable relocation still denotes a loader obligation.
    relocations = {f"import:{row['symbol']['name']}" for row in report["dynamic_relocations"]
                   if row["symbol"] is not None}
    for node in sorted(graph.labels.keys() - regions):
        if node not in relocations:
            raise ValueError(f"no region or dynamic relocation evidence for {node!r}")
        external.append([node, "external"])

    dynsym = subprocess.check_output(["readelf", "--dyn-syms", "-W", elf], text=True,
                                     env={**os.environ, "LC_ALL": "C"})
    api_entries = set()
    for address, name in DYNAMIC_FUNCTION.findall(dynsym):
        node = f"va:{int(address, 16):016x}"
        if node not in regions:
            raise ValueError(f"ELF API {name!r} has no inventory region at {address}")
        api_entries.add((name, node))
    if not api_entries:
        raise ValueError("no named SQLite ELF API entries")
    return {
        "graphId": graph.id,
        "apiEntries": [list(entry) for entry in sorted(api_entries)],
        "externalTargets": sorted(external),
        "instructionCounts": sorted(counts),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("inventory_report", type=Path)
    parser.add_argument("elf", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        graph = load_graph(read_json(args.graph))
        evidence = inventory_evidence(graph, read_json(args.inventory_report), args.elf)
        sidecar_hash = file_sha256(args.inventory_report)
        evidence["provenance"] = f"SQLite ELF .dynsym and exporter inventory sidecar sha256:{sidecar_hash}"
        load_evidence(graph, evidence)
        write_json(args.output, evidence)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

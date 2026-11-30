#!/usr/bin/env python3
"""Capture or export a single preprocessed C translation unit."""

import argparse
import re
import subprocess
from pathlib import Path

from capture import capture, read_capture
from clang_parser import parse
from cuts import load_presets, make_cuts
from graph import export, summary
from model import write_json
from policies import EDGE_POLICIES, EFFECT_POLICIES, function_filter


def produce(directory, output, *, scope, edges="resolved-direct", effects="syntax",
            presets=None, parser=parse, bridge=None):
    data, receipt = read_capture(directory)
    inventory = parser(data, receipt)
    config = {"scope": scope, "edges": edges, "effects": effects}
    graph, evidence, components = export(inventory, receipt, function_filter(**scope),
                                          EDGE_POLICIES[edges], EFFECT_POLICIES[effects], config)
    cuts = make_cuts(graph, evidence, components, presets or {})
    output = Path(output)
    output.mkdir(parents=True, exist_ok=False)
    graph_path = (output / "graph.value.json").resolve()
    write_json(graph_path, graph)
    write_json(output / "graph.evidence.json", evidence)
    write_json(output / "components.evidence.json", components)
    write_json(output / "cuts.json", cuts)
    result = summary(graph, evidence, cuts)
    write_json(output / "summary.json", result)
    if bridge is not None:
        wire = graph_path.with_suffix(".dasl")
        bridge = Path(bridge).resolve()
        # The bridge uses Lake's package environment from its own checkout.
        for action, args in (("encode", (graph_path, wire)), ("verify", (graph_path, wire))):
            subprocess.run([bridge, action, *args], cwd=bridge.parent.parent, check=True)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    take = commands.add_parser("capture", help="capture source and compiler provenance")
    take.add_argument("source")
    take.add_argument("output")
    take.add_argument("--compiler", default="clang-19")
    take.add_argument("--target", default="x86_64-linux-gnu")
    take.add_argument("--standard", default="gnu11")
    take.add_argument("--flag", action="append", default=[])
    take.add_argument("--parse-flag", action="append", default=[])
    take.add_argument("--amalgamation-sections", action="store_true")
    emit = commands.add_parser("export", help="export a captured TU")
    emit.add_argument("capture")
    emit.add_argument("output")
    emit.add_argument("--source", action="append", default=[])
    emit.add_argument("--include", action="append", default=[])
    emit.add_argument("--exclude", action="append", default=[])
    emit.add_argument("--edges", choices=EDGE_POLICIES, default="resolved-direct")
    emit.add_argument("--effects", choices=EFFECT_POLICIES, default="syntax")
    emit.add_argument("--presets", type=Path)
    emit.add_argument("--libclang")
    emit.add_argument("--bridge", type=Path)
    args = cli.parse_args()
    try:
        if args.action == "capture":
            capture(args.source, args.output, compiler=args.compiler, target=args.target,
                    standard=args.standard, flags=args.flag, parser_flags=args.parse_flag,
                    amalgamation_sections=args.amalgamation_sections)
        else:
            produce(args.capture, args.output, edges=args.edges, effects=args.effects,
                    scope={"sources": args.source, "include": args.include, "exclude": args.exclude},
                    presets=load_presets(args.presets) if args.presets else None,
                    parser=lambda data, receipt: parse(data, receipt, args.libclang),
                    bridge=args.bridge)
    except (ValueError, KeyError, OSError, ImportError, re.error, subprocess.CalledProcessError) as error:
        cli.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Replay the SQLite fixture matrix and summarize source-level comparisons."""

import argparse
import json
import re
import tomllib
from pathlib import Path

from capture import capture
from cuts import load_presets
from export import produce
from model import digest, write_json

TOOL = Path(__file__).resolve().parent
ROOT = TOOL.parent.parent
PROFILES = {
    "baseline": ("-O2", "-fPIC", "-DSQLITE_THREADSAFE=1"),
    "fts5-rtree": ("-O2", "-fPIC", "-DSQLITE_THREADSAFE=1",
                   "-DSQLITE_ENABLE_FTS5", "-DSQLITE_ENABLE_RTREE"),
}


def sources():
    for package in ("sqlite-source", "sqlite"):
        directory = ROOT / "corpus" / package
        manifest = tomllib.loads((directory / "package.toml").read_text())
        checksums = {path: checksum for checksum, path in
                     (row.split() for row in (directory / "upstream.sha256").read_text().splitlines())}
        for archive in manifest["archive"]:
            path = f"upstream/{archive['root']}/sqlite3.c"
            source = directory / path
            if digest(source.read_bytes()) != checksums[path]:
                raise ValueError(f"fixture hash mismatch: {source}")
            yield archive.get("version", manifest.get("version")), source.relative_to(ROOT), archive


def candidate_edges(graph_directory):
    evidence = json.loads((graph_directory / "graph.evidence.json").read_bytes())
    functions = {f["id"]: f for f in evidence["functions"]}
    return [
        {"caller": functions[site["caller"]]["symbol"],
         "target": functions[site["target"]]["symbol"],
         "callerId": site["caller"], "siteId": site["id"], "targetId": site["target"],
         "source": site["location"]["source"]}
        for site in evidence["sites"]
        if site["mode"] == "finite" and site["target"] is not None
        and functions[site["target"]]["symbol"] == "sqlite3GetVarint"
        and functions[site["caller"]]["location"].get("section") == "btree.c"
    ]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--compiler", default="clang-19")
    cli.add_argument("--bridge", type=Path)
    cli.add_argument("--version", action="append")
    cli.add_argument("--profile", action="append", choices=PROFILES)
    args = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the repository root so source coordinates are repository-relative")
    fixtures = list(sources())
    if set(args.version or []) - {version for version, _, _ in fixtures}:
        cli.error("unknown SQLite version")
    args.output.mkdir(parents=True, exist_ok=False)
    presets = load_presets(TOOL / "presets/sqlite.json")
    result = {"profiles": PROFILES, "runs": []}
    for version, source, archive in fixtures:
        if args.version and version not in args.version:
            continue
        for profile in args.profile or PROFILES:
            run = args.output / version / profile
            print(f"SQLite {version} {profile}", flush=True)
            capture(source, run / "capture", compiler=args.compiler, flags=PROFILES[profile],
                    amalgamation_sections=True)
            graph_dir = run / "graph"
            counts = produce(run / "capture", graph_dir,
                             scope={"sources": [re.escape(str(source))]},
                             presets=presets, bridge=args.bridge)
            result["runs"].append({
                "version": version, "profile": profile, "archive": archive["url"],
                "archiveSha256": archive["sha256"], "source": str(source),
                "sourceSha256": digest(source.read_bytes()), **counts,
                "btreeGetVarint": candidate_edges(graph_dir),
            })
    write_json(args.output / "measurements.json", result)


if __name__ == "__main__":
    main()

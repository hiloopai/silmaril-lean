#!/usr/bin/env python3
"""Check lifetime coverage against the pinned standalone Redis inventory and source."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib


HERE = Path(__file__).resolve().parent
SETTERS = {"expire", "expireat", "pexpire", "pexpireat"}
QUERIES = {"ttl", "pttl", "expiretime", "pexpiretime"}
DELEGATED = {"get", "set", "del", "lpush", "lpop", "persist"}


def check(redis_source):
    reference = json.loads((HERE / "reference.json").read_text())
    inventory = json.loads((HERE / "inventory.json").read_text())
    coverage = tomllib.loads((HERE / "coverage.toml").read_text())
    lifetime = tomllib.loads((HERE / "lifetime.toml").read_text())

    commit = reference["server"]["commit"]
    head = subprocess.check_output(["git", "-C", redis_source, "rev-parse", "HEAD"], text=True)
    if head.strip() != commit or inventory["server_commit"] != commit:
        raise ValueError(f"expected Redis source and inventory at {commit}")
    if "lifetime.toml" not in coverage["shards"] or lifetime["reference"] != "reference.json":
        raise ValueError("lifetime shard must be linked to the pinned ledger and reference")
    if set(lifetime["areas"]) - coverage["area"].keys():
        raise ValueError("lifetime shard names an unknown area")

    forms = lifetime["form"]
    if forms.keys() != SETTERS | QUERIES | DELEGATED:
        raise ValueError("lifetime forms differ from the supported setters, queries and delegates")
    if set(lifetime["setter_options"]["applies"]) != SETTERS:
        raise ValueError("setter option rules must apply to all four setters")
    if set(lifetime["query_seconds"]["applies"]) != {"ttl", "expiretime"}:
        raise ValueError("rounding rules must apply to both seconds queries")
    rows = {row["name"]: row for row in inventory["commands"] if "standalone-core" in row["profiles"]}
    for name in forms:
        if name not in rows:
            raise ValueError(f"{name} is missing from the standalone command inventory")
        if name in SETTERS | QUERIES:
            arity = -3 if name in SETTERS else 2
            if rows[name]["arity"] != arity or rows[name]["source"] not in forms[name]["server"]:
                raise ValueError(f"{name} arity or source differs from the standalone inventory")

    tracked = subprocess.check_output(
        ["git", "-C", redis_source, "ls-tree", "-rz", "--name-only", commit], text=True
    ).split("\0")
    source_paths = set(lifetime["evidence"]["upstream_tests"])
    for section in ("profile", "numeric_arguments", "setter_options", "query_seconds"):
        source_paths.update(lifetime[section]["server"])
    for form in forms.values():
        source_paths.update(form["server"])
    if missing := source_paths - set(tracked):
        raise ValueError(f"missing pinned Redis source paths: {sorted(missing)}")

    repo = HERE.parents[2]
    for field in ("defs", "theorems", "checks"):
        if not (repo / lifetime["evidence"][field]).is_file():
            raise ValueError(f"missing local lifetime evidence: {field}")
    print(f"Lifetime coverage matches {len(forms)} standalone forms and their pinned source paths.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("redis_source", help="Git checkout of the Redis commit in reference.json")
    check(parser.parse_args().redis_source)

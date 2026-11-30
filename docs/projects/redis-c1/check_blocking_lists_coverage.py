#!/usr/bin/env python3
"""Validate the experimental list scheduler shard against pinned Redis source."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib


HERE = Path(__file__).resolve().parent
FORMS = {"blpop", "brpop", "lpush", "rpush", "client|unblock", "multi", "exec"}


def check(redis_source):
    shard_name = "blocking-lists.toml"
    shard = tomllib.loads((HERE / shard_name).read_text())
    ledger = tomllib.loads((HERE / "coverage.toml").read_text())
    reference = json.loads((HERE / "reference.json").read_text())
    inventory = json.loads((HERE / "inventory.json").read_text())
    head = subprocess.check_output(["git", "-C", redis_source, "rev-parse", "HEAD"], text=True).strip()
    if head != reference["server"]["commit"] or head != inventory["server_commit"]:
        raise ValueError("Redis source and inventory must match the reference commit")
    if shard["release"] != reference["release"] or shard["release"] != inventory["release"]:
        raise ValueError("scheduler shard release differs from the reference")
    if shard_name not in ledger["shards"] or shard["reference"] != "reference.json":
        raise ValueError("scheduler shard must be linked to the ledger and reference")
    if set(shard["areas"]) - ledger["area"].keys():
        raise ValueError("scheduler shard names an unknown area")
    if shard["status"] != "experimental" or shard["inventory_profile"] != "standalone-core":
        raise ValueError("expected an experimental standalone-core shard")
    if shard["form"].keys() != FORMS:
        raise ValueError("scheduler shard forms differ from the scoped profile")

    rows = {row["name"]: row for row in inventory["commands"]
            if shard["inventory_profile"] in row["profiles"]}
    blockers = {name for name, row in rows.items()
                if row["family"] == "list" and "blocking" in row["flags"]}
    excluded = set(shard["excluded_blocking_list"])
    if blockers - FORMS != excluded or blockers & FORMS != {"blpop", "brpop"}:
        raise ValueError("scheduler shard must account for all pinned blocking list commands")

    sources = set(shard["evidence"]["upstream_tests"])
    for name, form in shard["form"].items():
        row = rows[name]
        if row["arity"] != form["arity"] or row["source"] not in form["server"]:
            raise ValueError(f"{name} arity or source differs from the pinned inventory")
        sources.update(form["server"])
    tracked = subprocess.check_output(
        ["git", "-C", redis_source, "ls-tree", "-rz", "--name-only", head], text=True,
    ).split("\0")
    if missing := sources - set(tracked):
        raise ValueError(f"missing pinned Redis source paths: {sorted(missing)}")

    repo = HERE.parents[2]
    for field in ("defs", "theorems", "checks", "probe"):
        if not (repo / shard["evidence"][field]).is_file():
            raise ValueError(f"missing local scheduler evidence: {field}")
    print(f"Blocking-list coverage matches {len(FORMS)} scoped forms and {len(excluded)} excluded list blockers.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("redis_source", help="Git checkout of the Redis commit in reference.json")
    check(parser.parse_args().redis_source)

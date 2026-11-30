#!/usr/bin/env python3
"""Check the direct-channel coverage shard against pinned Redis metadata."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib


HERE = Path(__file__).resolve().parent
FORMS = {"subscribe", "unsubscribe", "publish"}


def check(redis_source):
    def git(*argv):
        return subprocess.check_output(["git", "-C", redis_source, *argv], text=True)

    reference = json.loads((HERE / "reference.json").read_text())
    inventory = json.loads((HERE / "inventory.json").read_text())
    coverage = tomllib.loads((HERE / "coverage.toml").read_text())
    shard = tomllib.loads((HERE / "pubsub-coverage.toml").read_text())

    commit = reference["server"]["commit"]
    if git("rev-parse", "HEAD").strip() != commit or inventory["server_commit"] != commit:
        raise ValueError(f"expected Redis source and inventory at {commit}")
    if ("pubsub-coverage.toml" not in coverage["shards"]
            or shard["area"] not in coverage["area"]
            or shard["reference"] != "reference.json"
            or shard["inventory"] != "inventory.json"):
        raise ValueError("missing pub/sub shard, area, reference or inventory link")
    if set(shard["form"]) != FORMS:
        raise ValueError("the shard must cover exactly SUBSCRIBE, UNSUBSCRIBE and PUBLISH")

    profile = shard["profile"]["inventory"]
    rows = {row["name"]: row for row in inventory["commands"] if profile in row["profiles"]}
    for name, form in shard["form"].items():
        metadata = json.loads(git("show", f"{commit}:{form['source']}"))[name.upper()]
        row = rows[name]
        if (row["family"], metadata["group"]) != (shard["area"], shard["area"]):
            raise ValueError(f"unexpected inventory family or command group for {name}")
        if row["source"] != form["source"]:
            raise ValueError(f"unexpected source for {name}")
        if (row["arity"], row["handler"]) != (form["arity"], form["handler"]):
            raise ValueError(f"unexpected inventory arity or handler for {name}")
        if (metadata["arity"], metadata["function"]) != (form["arity"], form["handler"]):
            raise ValueError(f"unexpected pinned arity or handler for {name}")

    evidence = shard["evidence"]
    tracked = set(git("ls-tree", "-rz", "--name-only", commit).split("\0"))
    if missing := set(evidence["server"]) - tracked:
        raise ValueError(f"missing pinned source paths: {sorted(missing)}")
    repo = HERE.parents[2]
    for field in ("notes", "defs", "theorems", "checks", "audit", "probe"):
        if not (repo / evidence[field]).is_file():
            raise ValueError(f"missing local pub/sub evidence: {field}")
    print(f"Pub/sub coverage matches the three {profile} forms at {commit}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("redis_source", help="Git checkout of the Redis commit in reference.json")
    check(parser.parse_args().redis_source)

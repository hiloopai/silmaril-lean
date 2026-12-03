#!/usr/bin/env python3
"""Emit the matched benchmark configuration for the three verified SQLite stores."""

import collections
import json
from pathlib import Path
import tomllib

from fixture import CANDIDATE, HERE, REPO, SECTORS

OLEAN_ROOT = Path(".lake/build/lib/lean")


def binding(modules, reader):
    return {
        "imports": [modules[-1][0]],
        "reader": reader,
        "sources": [p.relative_to(REPO).as_posix() for _, p in modules],
        "oleans": [
            (OLEAN_ROOT.joinpath(*name.split(".")).with_suffix(".olean")).as_posix()
            for name, _ in modules
        ],
    }


def named_module(name):
    return name, HERE.joinpath(*name.split(".")).with_suffix(".lean")


def variant(sector):
    store = HERE / "stores" / str(sector)
    with (store / "Store.toml").open("rb") as source:
        metadata = tomllib.load(source)
    registry = [
        json.loads(line)
        for line in (store / metadata["registry_path"]).read_text(encoding="utf-8").splitlines()
    ]
    nodes = {row["module"]: (row["module"], store / row["source_path"]) for row in registry}
    kinds = collections.Counter(row["kind"] for row in registry)
    scope = f"HddSqlite.S{sector}"
    reader = named_module("HddSqlite.Reader")
    first_leaf = nodes[f"{metadata['module']}.Leaf_00000000"]
    second_leaf = nodes[f"{metadata['module']}.Leaf_00000001"]
    # Branch modules include one terminal per imported child. Count that child
    # only once when interpreting the module inventory as a binary tree.
    binary_nodes = sum(2 * len(row["bindings"]) - 1 for row in registry) - (len(registry) - 1)

    return {
        "sector_bytes": sector,
        "leaf_bytes": metadata["layout"]["leaf_bytes"],
        "fanout": metadata["layout"]["effective_fanout"],
        "topology": {
            "height": metadata["height"],
            "binary_nodes": binary_nodes,
            "modules": len(registry),
            "leaf_modules": kinds["leaf_blob"],
            "branch_modules": kinds["branch"] + kinds["root"],
            "stored_sectors": metadata["nonzero_page_count"],
            "stored_sector_bytes": sector * metadata["nonzero_page_count"],
        },
        "profiles": {
            "full": {
                "default": binding([*nodes.values(), reader, named_module(f"{scope}.Full")],
                                   f"{scope}.Full.read"),
            },
            "leaf": {
                "default": binding([first_leaf, reader, named_module(f"{scope}.FirstLeaf")],
                                   f"{scope}.FirstLeaf.read"),
                "padding": binding([second_leaf, reader, named_module(f"{scope}.SecondLeaf")],
                                   f"{scope}.SecondLeaf.read"),
            },
        },
    }


if __name__ == "__main__":
    candidate = json.loads((REPO / CANDIDATE).read_text(encoding="utf-8"))
    print(json.dumps({
        "input_sha256": candidate["sha256"],
        "zero": {"offset": 9, "length": 7},
        "padding": {"offset": 60440, "length": 1000},
        "variants": [variant(sector) for sector in SECTORS],
    }, indent=2))

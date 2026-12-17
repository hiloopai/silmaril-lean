#!/usr/bin/env python3
"""Compare region-partition manifests of the same input made with different splitters.

It reports counts and size distributions only. It does no timing and does not
extrapolate cost.

Usage: compare.py NAME=MANIFEST.json ... > summary.json
"""

import collections
import json
import sys
from pathlib import Path


def pct(values):
    if not values:
        return None
    s = sorted(values)
    pick = lambda r: s[max(0, min(len(s) - 1, int((len(s) - 1) * r + 0.5)))]
    return {"p50": pick(0.5), "p90": pick(0.9), "p99": pick(0.99), "max": s[-1], "n": len(s)}


def subtree_tokens(m, name):
    hits = [n for n in m["cst_nodes"] if n["kind"] == "section" and n["name"] == name]
    if not hits:
        return None, []
    n = hits[0]
    return n, m["tokens"][n["first_token"]:n["first_token"] + n["token_count"]]


def summarize(m):
    nodes = m["cst_nodes"]
    heuristic = collections.Counter(n["kind"] for n in nodes
                                    if n["leaf"] and n["provenance"].startswith("heuristic"))
    text, text_tokens = subtree_tokens(m, ".text")
    plt, plt_tokens = subtree_tokens(m, ".plt")
    return {
        "input": m["input"],
        "token_budget": m["producer"]["token_budget"],
        "tokens": len(m["tokens"]),
        "cst_nodes": len(nodes),
        "max_depth": max_depth(nodes),
        "token_length": pct([t["length"] for t in m["tokens"]]),
        "text_token_length": pct([t["length"] for t in text_tokens]),
        "leaf_kinds": dict(sorted(collections.Counter(t["kind"] for t in m["tokens"]).items())),
        "heuristic_leaves": dict(sorted(heuristic.items())),
        "refused_cuts": m["producer"]["refused_cuts"],
        "plt": None if plt is None else {
            "offset": plt["offset"], "length": plt["length"], "tokens": len(plt_tokens),
            "token_kinds": sorted({t["kind"] for t in plt_tokens})},
        "views": dict(sorted(collections.Counter(v["view"] for v in m["views"]).items())),
        "extents_not_token_aligned": sum(1 for v in m["views"]
                                         if v["meta"].get("aligned") is False),
    }


def max_depth(nodes):
    depth = {}
    for n in nodes:  # preorder: parents precede children
        depth[n["id"]] = 0 if n["parent"] is None else depth[n["parent"]] + 1
    return max(depth.values())


def heuristic_starts(m):
    return {n["offset"] for n in m["cst_nodes"] if n["provenance"].startswith("heuristic")}


def main():
    runs = {}
    for arg in sys.argv[1:]:
        name, _, path = arg.partition("=")
        runs[name] = json.loads(Path(path).read_text())
    if len({m["input"]["sha256"] for m in runs.values()}) != 1:
        raise SystemExit("manifests describe different inputs")
    out = {"runs": {k: summarize(m) for k, m in runs.items()}, "refines": {}}
    names = list(runs)
    for a, b in zip(names, names[1:]):
        sa, sb = heuristic_starts(runs[a]), heuristic_starts(runs[b])
        if sa and sb:
            out["refines"][f"{b} ⊇ {a}"] = {"holds": sa <= sb, "missing": len(sa - sb)}
    json.dump(out, sys.stdout, indent=1, ensure_ascii=False)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()

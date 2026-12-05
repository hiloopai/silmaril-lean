#!/usr/bin/env python3
"""Reduce #7446's Clang 19 physical-source census receipt to allowlisted explorer metadata.

Input is the `census.json` that #7446's `run-census.sh` (pinned commit, pinned Debian/Clang
image, exact vendored `sqlite3.c`) writes. The receipt holds counts and spans only; this
script keeps declaration class, kind, name, byte offsets and widths, and the supported
counters, checks them against the figures #7446's document states, and drops paths and
hashes of scratch files. No source text and no AST content is read or written.

    scripts/hdd-bench/sqlite-c-functions/run-census.sh /tmp/c-census   # at #7446's commit
    python3 -I tools/sqlite-census-explorer/clang.py /tmp/c-census/census.json \
        --out build/sqlite-census-explorer/clang.v1.json
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

SCHEMA = "silmaril.sqlite-census-explorer.clang-decls.v1"
PR_CLANG = {"pr": 7446, "branch": "codex/sqlite-c-functions-hdd",
            "commit": "ab5fe34e3826a84347126105464ba0d708ffdb7f"}
SOURCE_BYTES = 9_582_521
SOURCE_SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"
IMAGE = "debian:trixie-20261104@sha256:bfc36aecdece0387418759dba474aa856c026ca8087da3606b41b90ab0509c99"
CLANG_VERSION = "Debian clang version 19.1.7 (3+b1)"


def fail(message: str) -> None:
    sys.exit(f"clang.py: {message}")


def check(name: str, got: object, want: object, checks: list[dict]) -> None:
    if got != want:
        fail(f"{name}: receipt gives {got!r}, #7446 states {want!r}")
    checks.append({"check": name, "value": got, "result": "match"})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    r = json.loads(args.receipt.read_text())
    checks: list[dict] = []
    check("receipt schema", r["schema"], "silmaril.hdd.sqlite-c-functions.census.v1", checks)
    check("source bytes", r["source"]["bytes"], SOURCE_BYTES, checks)
    check("source SHA-256", r["source"]["sha256"], SOURCE_SHA256, checks)
    check("compiler", [r["compiler"]["version"], r["compiler"]["package"]],
          [CLANG_VERSION, "1:19.1.7-3+b1"], checks)
    check("AST generated in this run", r["ast"]["generated_in_run"], True, checks)
    check("calibration ran", "spans" in r["calibration"], True, checks)
    nodes = r["active_nodes"]
    check("AST nodes seen", nodes["ast_nodes_seen"], 526_936, checks)
    check("nodes with valid physical spans", nodes["all_physical_nodes"], 391_198, checks)
    top = r["classification"]["top_level"]
    for name, want in {"function_definition": 1611, "function_declaration": 380,
                       "struct_definition": 231, "struct_forward": 186, "union_definition": 10,
                       "typedef": 246, "variable": 80, "enum_forward": 15}.items():
        check(f"top-level {name}", top.get(name), want, checks)
    sel = r["selected_scope"]
    by = sel["by_class"]
    keys = ["count", "sum", "union", "p50", "p90", "p99", "max", "lt512", "eq512", "lt4096",
            "eq4096", "straddles4096"]
    stated = {"function_definition": [1611, 2_156_120, 2_156_120, 517, 2_957, 12_646, 72_961, 797, 4, 1500, 0, 379],
              "struct_definition": [231, 189_612, 189_524, 406, 1_838, 7_537, 17_341, 136, 0, 225, 0, 48],
              "union_definition": [10, 1_137, 1_137, 72, 122, 391, 391, 10, 0, 10, 0, 0]}
    for name, want in stated.items():
        check(f"{name} distribution", [by[name][k] for k in keys], want, checks)
    check("selected distribution", [sel["top_level"][k] for k in keys],
          [1852, 2_346_869, 2_346_495, 504, 2_687, 12_445, 72_961, 943, 4, 1735, 0, 427], checks)
    check("selected overlap bytes", sel["overlap_bytes"], 374, checks)

    rows = []
    for x in r["rows"]:
        if x["hi"] - x["lo"] != x["length"] or not 0 <= x["lo"] < x["hi"] <= SOURCE_BYTES:
            fail(f"bad span for {x['name']!r}")
        width = x["length"]
        rows.append({"class": x["class"], "kind": x["kind"], "name": x["name"],
                     "source_offset": x["lo"], "end_exclusive": x["hi"], "width": width,
                     "size_bucket": "> 4096" if width > 4096 else "= 4096" if width == 4096 else "< 4096",
                     "sector_4k": x["lo"] // 4096, "straddles_4k": x["lo"] // 4096 != (x["hi"] - 1) // 4096,
                     "leaf_32k": x["lo"] // 32768})
    rows.sort(key=lambda x: (x["source_offset"], x["end_exclusive"], x["class"], x["name"]))
    functions = [x for x in rows if x["class"] == "function_definition"]
    check("function rows", len(functions), 1611, checks)
    check("functions < 4096 / = 4096 / > 4096",
          [sum(x["width"] < 4096 for x in functions), sum(x["width"] == 4096 for x in functions),
           sum(x["width"] > 4096 for x in functions)], [1500, 0, 111], checks)

    doc = {
        "schema": SCHEMA,
        "provenance": {**PR_CLANG, "path": "scripts/hdd-bench/sqlite-c-functions/census.py",
                       "doc": "docs/projects/hdd-sqlite-c-functions.md",
                       "method": "run-census.sh from the pinned commit, rerun here in its pinned image; "
                                 "receipt reduced by tools/sqlite-census-explorer/clang.py"},
        "input": {"path": "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c",
                  "bytes": SOURCE_BYTES, "sha256": SOURCE_SHA256},
        "compiler": {"version": r["compiler"]["version"], "package": r["compiler"]["package"],
                     "image": IMAGE, "target": r["compiler"]["target"],
                     "flags": " ".join(a for a in r["compiler"]["argv"][1:-1]),
                     "deviations": r["compiler"]["deviations"]},
        "ast": {"canonical_bytes": r["ast"]["bytes"], "canonical_sha256": r["ast"]["sha256"],
                "native_bytes": r["ast"]["native_bytes"], "format": r["ast"]["format"],
                "note": "Scratch artifact; not published. Native IDs are process addresses, so only "
                        "the canonicalized hash is expected to repeat."},
        "nodes": {k: nodes[k] for k in ("ast_nodes_seen", "all_physical_nodes",
                                         "top_level_physical_nodes", "nested_physical_nodes")},
        "exclusions": nodes["exclusions"],
        "classification": r["classification"],
        "selected": {"classes": sel["classes"], "by_class": by, "all": sel["top_level"],
                     "overlap_bytes": sel["overlap_bytes"]},
        "scope_note": r["scope_note"],
        "checks": checks,
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    print(f"{len(checks)} checks matched; {len(rows)} declaration rows -> {args.out}")


if __name__ == "__main__":
    main()

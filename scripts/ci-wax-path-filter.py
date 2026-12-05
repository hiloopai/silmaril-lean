#!/usr/bin/env python3
"""Check the Wax path-filter cases that control the stitched text lane."""

import fnmatch
import re
from pathlib import Path


FILTERS = Path(".github/paths-filter.yml")


def read_filters():
    filters = {}
    current = None
    for line in FILTERS.read_text(encoding="utf-8").splitlines():
        header = re.fullmatch(r"([A-Za-z0-9-]+):", line)
        if header:
            current = header.group(1)
            filters[current] = []
            continue
        path = re.fullmatch(r"  - '([^']+)'", line)
        if path and current is not None:
            filters[current].append(path.group(1))
    return filters


def matches(filters, name, path):
    return any(fnmatch.fnmatchcase(path, pattern) for pattern in filters[name])


def main():
    filters = read_filters()
    required = {"lean", "wax-conformance", "wax-full-text"}
    missing = required - filters.keys()
    if missing:
        raise SystemExit(f"missing path filters: {', '.join(sorted(missing))}")

    fixture = "tests/wax-full/text/cond/owner/init_complement.wax"
    harness = "tests/wax-full/harness.py"
    docs = "docs/projects/wasm-wax-conformance.md"

    cases = {
        "fixture": (fixture, True, True, False, True),
        "harness": (harness, True, True, False, True),
        "docs": (docs, True, False, False, False),
    }
    for name, (path, baseline, text, lean, effective_lean) in cases.items():
        actual = (
            matches(filters, "wax-conformance", path),
            matches(filters, "wax-full-text", path),
            matches(filters, "lean", path),
            matches(filters, "lean", path) or matches(filters, "wax-full-text", path),
        )
        expected = (baseline, text, lean, effective_lean)
        if actual != expected:
            raise SystemExit(f"{name} case for {path}: expected {expected}, got {actual}")
        print(
            f"{name}: wax-conformance={actual[0]} wax-full-text={actual[1]} "
            f"lean-filter={actual[2]} effective-lean={actual[3]}"
        )


if __name__ == "__main__":
    main()

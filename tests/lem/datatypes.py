#!/usr/bin/env python3
"""Check top-level datatype groups and diagnostics at the shared pinned Lem revision."""

import sys
import tempfile
from pathlib import Path

from check import HERE, URL, fetch, run, type_errors


# Each row counts groups, declarations and exercised constructors respectively.
ROWS = {
    "backends/types": (7, 8, 7),
    "ident_backend/basic_type": (6, 6, 7),
    "ident_backend/basic_typedefs": (23, 31, 24),
    "ocaml_light/caml_typedef": (56, 61, 145),
    "library/maybe + word": (2, 2, 3),
    "backends/coq_test (first 14)": (14, 15, 19),
    "ppcmem-model/machineDefTypes": (55, 55, 273),
}

# Each original name section is also tested with an unsupported replacement.
RESTRICTIONS = ["unsupported variable name restriction"] * 2
# The remaining Coq examples change parameters or have no finite value.
COQ = ["unsupported recursive occurrence", "type group has a reused head or lacks"]
ERRORS = {
    11: "unknown type", 12: "wrong argument kinds", 13: "wrong argument kinds",
    67: "duplicate type", 68: "duplicate type", 70: "duplicate parameter",
    71: "duplicate fields", 72: "duplicate fields",
    73: "duplicate fields", 74: "unknown type",
    75: "duplicate constructors", 76: "duplicate constructors",
    77: "duplicate constructors",
    80: "unbound type variable", 81: "unbound type variable", 82: "unbound type variable",
    83: "wrong argument kinds", 84: "wrong argument kinds", 85: "wrong argument kinds",
    86: "expected a fully specified", 87: "expected a fully specified",
    169: "expected a name restriction", 170: "name restriction on a type abbreviation",
}


def check(work, remote):
    src = fetch(work, remote)
    snippets = type_errors(src, work)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Datatype.Tests")
    rows = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", HERE / "Datatypes.lean", src,
               *(snippets[i-1] for i in ERRORS)).decode().splitlines()
    for (name, counts), row in zip(ROWS.items(), rows[:len(ROWS)], strict=True):
        if tuple(map(int, row.split())) != counts:
            raise SystemExit(f"{name} gave unexpected counts {row}")
        print(f"{name} passed with {row}")
    diagnostics = RESTRICTIONS + COQ + list(ERRORS.values())
    for expected, row in zip(diagnostics, rows[len(ROWS):], strict=True):
        if not row.startswith(expected):
            raise SystemExit(f"Expected {expected!r}, got {row!r}")
    groups, decls, ctors = map(sum, zip(*ROWS.values()))
    print(f"{groups} groups, {decls} declarations, {ctors} constructors, "
          f"{len(diagnostics)} expected diagnostics")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Datatype.Adapter.Tests",
        "+Silmaril.Logic.Lem.Standard.Defs")
    for replay in ("DatatypeAdapter.lean", "DatatypeRecords.lean"):
        print(run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", HERE / replay, src).decode().strip())


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/datatypes.py [local Lem repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), remote)

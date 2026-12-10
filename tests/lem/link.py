#!/usr/bin/env python3
"""Replay source linker regressions with the pinned Lem compiler and OCaml."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check import URL, fetch, run

CASES = b"""
module
import Lean.Data.Json
import Silmaril.Logic.Lem.Elaboration.Tests
import Silmaril.Logic.Lem.Elaboration.Examples.Defs
meta import Silmaril.Logic.Lem.Elaboration.Tests
meta import Silmaril.Logic.Lem.Elaboration.Examples.Defs
open Silmaril.Logic.Lem.Elaboration
#eval IO.println (Lean.toJson (Examples.sources, Tests.accepted, Tests.rejected)).compress
"""


def translate(src, d, sources, target):
    d.mkdir()
    for name, text in sources:
        if not re.fullmatch(r"[a-z]+\.lem", name):
            raise SystemExit(f"unexpected test filename {name!r}")
        (d / name).write_text(text, encoding="utf-8")
    return subprocess.run(
        [src / "bin/lem", target, "-wl", "ign", "-auxiliary_level", "all",
         *(name for name, _ in sources)],
        cwd=d, env=dict(os.environ, LEMLIB=str(src / "library")),
        capture_output=True, text=True,
    )


def assertions(d, expected):
    # All replay assertions in each case come from one file. Upstream's
    # run_test exits on the first failure, which must come last.
    aux = [p.stem.removesuffix("Auxiliary") for p in d.glob("*Auxiliary.ml")]
    if len(aux) != 1 or not expected:
        raise SystemExit(f"{d.name} expected one assertion file")
    files = sorted(p.name for p in d.glob("*.ml"))
    order = run("ocamldep", "-sort", *files, cwd=d, text=True).split()
    run("ocamlc", "-o", "replay", *order, cwd=d)
    result = subprocess.run([d / "replay"], cwd=d, capture_output=True, text=True)
    rows = re.findall(r"^(\w+): (ok|FAILED)$", result.stdout, flags=re.M)
    actual = [[[aux[0].capitalize(), label], status == "ok"] for label, status in rows]
    if actual != expected or result.returncode != int(not expected[-1][1]):
        raise SystemExit(f"{d.name} expected {expected}, got {actual}, exit {result.returncode}")


def check(work, remote):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Elaboration.Tests",
        "+Silmaril.Logic.Lem.Elaboration.Examples.Thms")
    demo, (good, bad) = json.loads(run("lake", "env", "lean", "--stdin", input=CASES))
    good.append((demo, [[["B", "p"], True], [["B", "q"], True]]))
    for i, (sources, expected) in enumerate(good):
        d = work / f"good-{i}"
        r = translate(src, d, sources, "-ocaml")
        if r.returncode:
            raise SystemExit(f"{d.name} translation failed\n{r.stderr}")
        assertions(d, expected)
    for i, (sources, _) in enumerate(bad):
        r = translate(src, work / f"bad-{i}", sources, "-hol")
        if r.returncode != 1 or not any(msg in r.stderr for msg in
                ("Type error", "Unknown dependency", "Circular build")):
            raise SystemExit(f"bad-{i} expected a type or dependency error\n{r.stderr}")
    count = sum(len(expected) for _, expected in good)
    print(f"{len(good)} OCaml developments, {count} matching assertion values, "
          f"{len(bad)} matching HOL-target rejections")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/link.py [path-to-local-lem-repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), remote)

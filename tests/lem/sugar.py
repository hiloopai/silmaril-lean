#!/usr/bin/env python3
"""Evaluate ten original higher expression definitions from the shared Lem pin."""

import json
from pathlib import Path
import re
import sys
import tempfile

from check import URL, fetch, run


TESTS = [48, 49, 50, 51, 53, 57, 59, 60, 61, 62]
PRELUDE = """let (&&) x y = if x then y else false
val test48 : set bool
val test49 : set bool
val test50 : set (bool * bool)
val test51 : set bool -> list bool -> set (bool * bool)
val test53 : set bool
val test62 : bool -> list (bool * bool) -> list bool
"""
CLAIMS = """
assert implicit : exists (false IN test48). true
assert explicit : exists (true IN test49). true
assert whole : exists ((true,false) IN test50). true
assert strict : exists ((true,true) IN test51 {true} [false]). true
assert image : exists ((true,false) IN test51 {true} [false]). true
assert empty : exists (x IN test53). x
assert first : test57
assert second : test59
assert third : test60
assert both : test61
assert projection : exists (y MEM (test62 false [(false,true)])). y
"""


def check(work, remote):
    src = fetch(work, remote)
    text = (src / "tests/ident_backend/basic_exprs.lem").read_text(encoding="utf-8")
    lines = []
    for n in TESTS:
        line, = re.findall(rf"^let test{n}\b.*$", text, flags=re.M)
        lines.append(line)
    source = json.dumps(PRELUDE + "\n".join(lines) + CLAIMS)
    driver = work / "Replay.lean"
    driver.write_text(f"""module
import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Sugar.Adapter.Standard
open Silmaril.Logic.Lem

private def sources : Elaboration.Sources := [("sample.lem", {source})]
private def check (target : Surface.Target) : Bool :=
  let c := Sugar.Adapter.standard target (Sugar.Sets.realizes_bind Core.TypeModel.unit)
  let results := (Elaboration.linkSourcesWith _ _ c.hooks sources).map fun d =>
    d.development.claims.map Elaboration.Claim.run
  results.toOption == some [true, true, true, false, true, false, false, true, true, true, true]

#guard check .hol
#guard check .isabelle
""", encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Adapter.Standard")
    run("lake", "env", "lean", "-DwarningAsError=true", driver)
    print("10 pinned definitions matched all 11 expected claim results for both HOL and Isabelle")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/sugar.py [local Lem repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), remote)

#!/usr/bin/env python3
"""Evaluate collections, quantifiers and do blocks from the shared Lem pin."""

import json
from pathlib import Path
import re
import sys
import tempfile

from check import URL, fetch, run


TESTS = range(48, 63)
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
assert inhabited : test58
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
    monad = (src / "tests/ident_backend/do_notation.lem").read_text(encoding="utf-8")
    first, _ = monad.split("let test4")
    prefix, body = first.split("let test1")
    blocks = json.dumps(prefix + """
val test2 : maybe nat
val test3 : maybe nat
let test1""" + body + """
val extract : maybe nat -> list nat
let extract x = match x with Nothing -> [] | Just y -> [y] end
let first = extract test1
let second = extract test2
let third = extract test3
""")
    driver = work / "Replay.lean"
    template = Path(__file__).with_name("Sugar.lean").read_text(encoding="utf-8")
    driver.write_text(template + f"""
private def sample : String := {source}
#guard check .hol sample
#guard check .isabelle sample

private def actions : String := {blocks}
#guard (blocks .hol actions).toOption == some [[4],[],[]]
#guard (blocks .isabelle actions).toOption == some [[4],[],[]]
""", encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Adapter.Tests")
    run("lake", "env", "lean", "-DwarningAsError=true", driver)
    print("15 pinned definitions matched 12 claims and 16 membership probes for both HOL and Isabelle")
    print("3 pinned Maybe blocks matched Just 4, Nothing and Nothing for both targets")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/sugar.py [local Lem repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), remote)

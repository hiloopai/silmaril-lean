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


def backend_examples(src):
    """All forty definitions in the collection section, preserving comments and line breaks."""
    text = (src / "tests/backends/exps.lem").read_text(encoding="utf-8")
    prelude = "open import Num Basic_classes Set\n" + text[:text.index("let test1")] + """
val (<) : nat -> nat -> bool
let (<) x y = natLess x y
val (>) : nat -> nat -> bool
let (>) x y = natLess y x
"""
    section = text[text.index("let test23"):text.index("let test68")]
    blocks = re.findall(r"(^let test(\d+)\b.*?)(?=^let test\d+\b|\Z)", section, re.M | re.S)
    keys = set(range(23, 50)) | set(range(52, 61)) | {71, 78, 79, 80}
    if len(blocks) != len(keys) or {int(key) for _, key in blocks} != keys:
        raise ValueError("unexpected collection tests in exps.lem")
    logical = {30, 38}  # The second binder ranges over a predicate on nat.
    executable = prelude + "val test71 : list (list nat) -> bool\n"
    executable += "".join(block for block, key in blocks if int(key) not in logical)
    restricted = [block for block, key in blocks if int(key) in logical]
    return executable, [prelude + block for block in restricted], "".join(restricted).rstrip("\n")


def check(work, remote):
    src = fetch(work, remote)
    collections, logical, certified = backend_examples(src)
    text = (src / "tests/ident_backend/basic_exprs.lem").read_text(encoding="utf-8")
    lines = []
    for n in TESTS:
        line, = re.findall(rf"^let test{n}\b.*$", text, flags=re.M)
        lines.append(line)
    source = json.dumps(PRELUDE + "\n".join(lines) + CLAIMS)
    monad = (src / "tests/ident_backend/do_notation.lem").read_text(encoding="utf-8")
    prefix, first, fifth, sixth = re.split(r"(?=^let test[156]\b)", monad, flags=re.M)
    prefix = "open import Num\n" + prefix
    prefix += """
val test2 : maybe nat
val test3 : maybe nat
val test4 : maybe nat
val test6 : (nat -> maybe nat) -> nat -> maybe nat
"""
    probes = """
val extract : maybe nat -> list nat
let extract x = match x with Nothing -> [] | Just y -> [y] end
let first = extract test1
let second = extract test2
let third = extract test3
let fourth = extract test4
let sixth = extract (test6 M.return 3)
"""
    strict = prefix + first + sixth + probes
    blocks = prefix + first + fifth + sixth + probes + """
val triple : maybe (nat * nat * nat) -> list nat
let triple x = match x with Nothing -> [] | Just (a,b,c) -> [a;b;c] end
let fifth = triple test5
"""
    driver = work / "Replay.lean"
    template = Path(__file__).with_name("Sugar.lean").read_text(encoding="utf-8")
    driver.write_text(template + f"""
private def sample : String := {source}
#guard check .hol sample
#guard check .isabelle sample

private def collections : String := {json.dumps(collections)}
private def logical : List String := {json.dumps(logical)}
#guard (Sugar.Standard.Logical.Backend.query.val.getLast?.map fun file =>
  String.intercalate "\\n" ((file.source.splitOn "\\n").drop 2)) == some {json.dumps(certified)}
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (checkCollections t collections).toOption == some true && logical.all (needsFull t)

private def actions : String := {json.dumps(strict)}
private def allSix : String := {json.dumps(blocks)}
#guard Sugar.MaybeBlock.src.val.map Surface.File.source == [{json.dumps(fifth)}]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (blocks t actions ["first","second","third","fourth","sixth"]).toOption == some [[4],[],[],[3],[10]]
#guard [Surface.Target.hol, .isabelle].all fun t =>
  rejection t allSix == some "do pattern requires coverage" &&
  (completed t allSix ["first","second","third","fourth","fifth","sixth"]).toOption ==
    some [[4],[],[],[3],[1,1,1],[10]] &&
  (completed t (allSix.replace "1 <-" "2 <-") ["fifth"]).toOption == some [[]]
""", encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Adapter.Tests",
        "+Silmaril.Logic.Lem.Sugar.MaybeBlock.Thms", "+Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend",
        "+Silmaril.Logic.Lem.Sugar.Standard.Logical.Thms")
    run("lake", "env", "lean", "-DwarningAsError=true", driver)
    print("15 pinned definitions matched 12 claims and 16 membership probes for both HOL and Isabelle")
    print("38 backend definitions ran on each target. Tests 30 and 38 matched the typed logical certificates.")
    print("6 original Maybe blocks, 3 imported constructor claims and the numeric list block passed on each target")
    print("Test 5 requires the explicit case model and yielded Just (1,1,1). Changing the pattern to 2 reaches the supplied point.")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/sugar.py [local Lem repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), remote)

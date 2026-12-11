#!/usr/bin/env python3
"""Evaluate collections, quantifiers and do blocks from the shared Lem pin."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from check import URL, fetch, run


TESTS = range(48, 63)
PRELUDE = """let (&&) x y = if x then y else false
val test48 : set bool
val test49 : set bool
val test50 : set (bool * bool)
val test51 : set bool -> list bool -> set (bool * bool)
val test53 : set bool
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
    executable = prelude
    executable += "".join(block for block, key in blocks if int(key) not in logical)
    restricted = [block for block, key in blocks if int(key) in logical]
    return executable, [prelude + block for block in restricted], "".join(restricted).rstrip("\n")


def pattern_examples(src):
    """Empty record and constructor domains, and two cross products."""
    text = (src / "tests/backends/pats3.lem").read_text(encoding="utf-8")
    lines = []
    for name in ("type t1", "type t3", "let test47", "let test48", "let test49", "let test54", "let test55"):
        line, = re.findall(rf"^{name}\b.*$", text, re.M)
        lines.append(line)
    warn = (src / "tests/backends/warn.lem").read_text(encoding="utf-8")
    test, = re.findall(r"^let test0\b.*$", warn, re.M)
    return ("open import Num\nval (<) : nat -> nat -> bool\nlet (<) x y = natLess x y\n"
            + "\n".join([*lines, test]))


def reference(work, src, certified, rows, fifth):
    """Inspect both logical translations and run the separate OCaml backend."""
    env = dict(os.environ, LEMLIB=str(src / "library"))
    run("make", "ocaml-libs", cwd=src / "library", env=env)
    run("make", "extract_zarith", cwd=src / "ocaml-lib")
    for stem, text in [("pinned", certified), ("rows", rows)]:
        (work / f"{stem}.lem").write_text("open import Pervasives_extra\n" + text, encoding="utf-8")
    # Delay the mismatch until the OCaml test can catch it. Reuse the
    # original module's bind and return without changing any of its tests.
    miss = fifth.replace("let test5 =", "let missed () =").replace("1 <-", "2 <-")
    (work / "missed.lem").write_text("open import Pervasives_extra Do_notation\n" + miss, encoding="utf-8")
    run(src / "lem", "-wl", "ign", "-hol", "-isa", "-ocaml", "-outdir", work,
        "pinned.lem", "rows.lem", src / "tests/ident_backend/do_notation.lem", "missed.lem",
        cwd=work, env=env)

    # A mismatched row cannot falsify the universal in either logical translation.
    # The do pattern instead appears as a one-arm case or a pattern bind.
    for filename, fragment in [
        ("rowsScript.sml", "((T,a,b) IN LIST_TO_SET rows) ==> p n"),
        ("Rows.thy", r"( Set.member (True,a,b) (set rows)) \<longrightarrow> p n"),
        ("do_notationScript.sml", "(case (n ) of ( (SUC 0) ) => m$return (x,y,z) )"),
        ("Do_notation.thy", "(Suc 0) <- M.return y ; in M.return (x,y,z)"),
    ]:
        printed = " ".join((work / filename).read_text(encoding="utf-8").split())
        if fragment not in printed:
            raise ValueError(f"missing pattern translation in {filename}")

    # Normalize both levels of Pset before comparing. The original OCaml
    # universal uses a partial pattern parameter, unlike the guarded formulas.
    (work / "checks.ml").write_text("""
let pairs s = Pset.elements s |>
  List.map (fun (m,n) -> (List.sort compare (Pset.elements m),n)) |> List.sort compare
let () =
  assert (pairs Pinned.test30 = [([1;2],1); ([1;2],2); ([3;4],3); ([3;4],4)]);
  assert (not Pinned.test38);
  let rows = [(false,7,8);(true,1,2);(true,2,1);(true,3,3)] in
  assert (pairs (Rows.graph (fun _ -> true) rows) = [([1;2],1);([1;2],2);([3],3)]);
  assert (try ignore (Rows.bound (fun _ -> true) rows); false with Match_failure _ -> true);
  assert (try ignore (Missed.missed ()); false with Match_failure _ -> true);
  let open Do_notation in
  assert (test1 = Some 4 && test2 = None && test3 = None && test4 = Some 3);
  assert (test5 = Some (1,1,1) && test6 M.return 3 = Some 10)
""", encoding="utf-8")
    lib = src / "ocaml-lib/_build_zarith"
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib,
        "-I", lib / "num_impl_zarith", lib / "extract.cmxa", "pinned.ml", "rows.ml",
        "do_notation.ml", "missed.ml", "checks.ml", "-o", "checks", cwd=work)
    run(work / "checks", cwd=work)
    print("HOL4 and Isabelle guard the universal. OCaml raised Match_failure on the inactive row.")
    print("The fifth do pattern has no failure arm. OCaml raised Match_failure when the numeral was changed to 2.")
    print("Generated OCaml passed the two nested set examples and six Maybe blocks.")


def check(work, remote, with_reference=False):
    src = fetch(work, remote)
    collections, logical, certified = backend_examples(src)
    text = (src / "tests/ident_backend/basic_exprs.lem").read_text(encoding="utf-8")
    lines = []
    for n in TESTS:
        line, = re.findall(rf"^let test{n}\b.*$", text, flags=re.M)
        lines.append(line)
    source = json.dumps(PRELUDE + "\n".join(lines) + CLAIMS)
    record, = re.findall(r"^type t2\b.*$", text, flags=re.M)
    test66, = re.findall(r"^let test66\b.*$", text, flags=re.M)
    projection = record + "\n" + test66
    monad = (src / "tests/ident_backend/do_notation.lem").read_text(encoding="utf-8")
    prefix, first, fifth, sixth = re.split(r"(?=^let test[156]\b)", monad, flags=re.M)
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
    client = "open import Pervasives_extra Do_notation\n" + probes + """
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

#guard (Sugar.Standard.Logical.Projection.query.val.getLast?.map fun file =>
  String.intercalate "\\n" ((file.source.splitOn "\\n").drop 1)) == some {json.dumps(projection)}

private def patterns : String := {json.dumps(pattern_examples(src))}
#guard [Surface.Target.hol, .isabelle].all fun t => (checkPatterns t patterns).toOption == some true

private def actions : String := {json.dumps(strict)}
private def allSix : String := {json.dumps(monad)}
private def client : String := {json.dumps(client)}
#guard Sugar.MaybeBlock.src.val.map Surface.File.source == [{json.dumps(fifth)}]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (blocks t actions ["first","second","third","fourth","sixth"]).toOption == some [[4],[],[],[3],[10]]
#guard [Surface.Target.hol, .isabelle].all fun t =>
  rejection t allSix == some "do pattern requires coverage" &&
  (completed t allSix client ["first","second","third","fourth","fifth","sixth"]).toOption ==
    some [[4],[],[],[3],[1,1,1],[10]] &&
  (completed t (allSix.replace "1 <-" "2 <-") client ["fifth"]).toOption == some [[]]
""", encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Adapter.Tests",
        "+Silmaril.Logic.Lem.Sugar.Standard.Tests",
        "+Silmaril.Logic.Lem.Sugar.MaybeBlock.Thms", "+Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend",
        "+Silmaril.Logic.Lem.Sugar.Standard.Logical.Thms")
    if with_reference:
        with driver.open("a", encoding="utf-8") as f:
            f.write('\n#eval IO.println (String.intercalate "\\n" '
                    '(Sugar.Standard.Logical.Rows.query.val.map Surface.File.source))\n')
    output = run("lake", "env", "lean", "-DwarningAsError=true", driver)
    print("15 pinned definitions matched 12 claims and 16 membership probes for both HOL and Isabelle")
    print("38 backend definitions ran on each target. Tests 30 and 38 matched the source of the logical value theorems.")
    print("Basic_exprs test 66 matched the source of the logical file and export certificates.")
    print("Six original Pats3 and Warn quantifiers passed on both targets, including two cross products.")
    print("The unchanged Do_notation client, 3 constructor claims and the numeric list block passed with test imports.")
    print("Test 5 requires the explicit case model and yielded Just (1,1,1). Changing the pattern to 2 reaches the supplied point.")
    if with_reference:
        reference(work, src, certified, output.decode("utf-8"), fifth)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?")
    parser.add_argument("--reference", action="store_true", help="build Lem and run its OCaml output")
    args = parser.parse_args()
    remote = str(args.repository.resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), remote, args.reference)

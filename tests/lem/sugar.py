#!/usr/bin/env python3
"""Evaluate collections, quantifiers and do blocks from the shared Lem pin."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check import REV, URL, fetch, run
from structural_native import HOL_REV, ISA_REV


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
    prelude = "open import Num\nval (<) : nat -> nat -> bool\nlet (<) x y = natLess x y\n"
    return prelude + "\n".join([*lines, test]), "\n".join(lines[-2:])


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


def native(work, src, definitions, projection, unused, pair_queries, hol, isabelle):
    """Check the actual target equations and expected refusals on the pinned sources."""
    env = dict(os.environ, LEMLIB=str(src / "library"))
    laws = Path(__file__).resolve().parent / "sugar"

    def emit(target, lines, fails=False, stem="printed"):
        path = work / (stem + ".lem")
        path.write_text("open import Pervasives_extra\n" + "\n".join(lines), encoding="utf-8")
        r = subprocess.run([src / "lem", "-" + target, "-print_env", "-wl", "ign", path.name],
                           cwd=work, env=env, text=True, capture_output=True)
        if f"module {stem.capitalize()} = struct" not in r.stdout:
            raise ValueError(f"failed to check {stem} definitions on {target}")
        if unused in lines and "  val test58 : forall 'a. bool" not in r.stdout.splitlines():
            raise ValueError(f"unexpected scheme for the unused existential binder on {target}")
        if fails:
            if r.returncode != 1 or "cannot generate code for unrestricted set comprehension" not in r.stderr:
                raise ValueError("unexpected Isabelle translation for an explicit unrestricted set")
        elif r.returncode:
            raise ValueError(r.stderr)
        return r.stdout

    def adjust(name, old, new="", dest=None):
        # Only edit theory headers. In particular, retain the one-arm case.
        printed = (work / name).read_text(encoding="utf-8")
        if printed.count(old) != 1:
            raise ValueError(f"expected one {old!r} in {name}")
        (work / (dest or name)).write_text(printed.replace(old, new), encoding="utf-8")

    implicit, explicit, pairs, mixed, empty, seconds = definitions.splitlines()
    emit("hol", [implicit, explicit, pairs, mixed, empty, seconds, projection, pair_queries])
    emit("isa", [explicit], fails=True)
    emit("isa", [pairs], fails=True)
    emit("hol", [unused], stem="unused")
    emit("isa", [implicit, mixed, empty, unused, seconds, projection, pair_queries])
    # The pin ignores a bare binder when collecting used type variables.
    # Applying an unconstrained function at that variable is a real use.
    (work / "observed.lem").write_text("let bad = exists x y . y x\n", encoding="utf-8")
    for target in ("hol", "isa"):
        text = emit(target, [unused, "let reversed = forall a b . b",
                             "let both = exists x y . if x then y else x", "let use = test58"], stem="hidden")
        exports = text.split("module Hidden = struct", 1)[1].splitlines()
        if not all(f"  val {name} : forall 'a. bool" in exports for name in ("test58", "reversed", "use")):
            raise ValueError(f"missing hidden type parameter on {target}")
        if "  val both : bool" not in exports:
            raise ValueError(f"unexpected parameter for two observed names on {target}")
        r = subprocess.run([src / "lem", "-" + target, "-wl", "ign", "observed.lem"],
                           cwd=work, env=env, text=True, capture_output=True)
        if r.returncode != 1 or "unconstrained polymorphic let expression" not in r.stderr:
            raise ValueError(f"expected ambiguous quantified application on {target}")
    print("Both pin selections retain test58's hidden type and reject the ambiguous application.")
    print("HOL4 emitted all five polymorphic sets. Isabelle refused explicit unrestricted tests 49 and 50.")
    if hol:
        if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
            raise ValueError("expected the pinned HOL4 checkout")
        adjust("printedScript.sml", "open lem_pervasives_extraTheory;")
        shutil.copy(laws / "productScript.sml", work)
        run(hol / "bin/Holmake", "productTheory.uo", cwd=work)
        print("HOL4 proved both Pats3 list universals for arbitrary predicates and inputs.")
        print("HOL4 proved the five set laws, ordered list projection and test66 = {2}.")

        adjust("unusedScript.sml", "open lem_pervasives_extraTheory;")
        result = subprocess.run([hol / "bin/Holmake", "unusedTheory.uo"], cwd=work,
                                text=True, capture_output=True)
        if result.returncode == 0 or "Nullary definition failed" not in result.stdout + result.stderr:
            raise ValueError("expected HOL4 to refuse the hidden type variable in test58")
        print("HOL4 refused the printed nullary definition of test58.")

        # Lem qualifies return and bind with m$ but puts both definitions
        # in the enclosing theory. Name the isolated theory m, retaining
        # every equation, including the one-arm case for test5.
        adjust("do_notationScript.sml", "open lem_pervasives_extraTheory;")
        adjust("do_notationScript.sml", 'new_theory "do_notation"', 'new_theory "m"', "mScript.sml")
        adjust("missedScript.sml", "open lem_pervasives_extraTheory do_notationTheory;", "open mTheory;")
        shutil.copy(laws / "casesScript.sml", work)
        run(hol / "bin/Holmake", "casesTheory.uo", cwd=work)
        print("HOL4 proved the first five do results and the sixth equation for all inputs in theory m.")
        print("HOL4 proved that the reached mismatch returns ARB at the whole option type.")
    if isabelle:
        if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
            raise ValueError("expected Isabelle2026")
        adjust("Printed.thy", '  "LEM.Lem_pervasives_extra"')
        shutil.copy(laws / "Product.thy", work)
        adjust("Do_notation.thy", 'theory "Do_notation"', 'theory "M"', "M.thy")
        adjust("M.thy", '  "LEM.Lem_pervasives_extra"')
        root = work / "ROOT"
        build = ["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", work]
        root.write_text("session LemMaybeRaw = HOL +\n  theories M\n", encoding="utf-8")
        raw = subprocess.run(build, text=True, capture_output=True)
        diagnostic = raw.stdout + raw.stderr
        if not raw.returncode or "Inner syntax error" not in diagnostic or "in M.return" not in diagnostic:
            raise ValueError("expected Main to reject the first printed do block")
        shutil.copy(laws / "DoSyntax.thy", work)
        shutil.copy(laws / "Cases.thy", work)
        adjust("M.thy", "  Main\n", "  DoSyntax\n")
        adjust("Missed.thy", '  "LEM.Lem_pervasives_extra"\n  "Do_notation"', '  "M"')
        root.write_text("session LemSugar = HOL +\n  theories Product Cases\n", encoding="utf-8")
        run(*build)
        print("Isabelle Main rejected do M. With DoSyntax the kernel proved the five values,")
        print("the sixth equation and the reached mismatch equal to undefined at the whole option type.")
        print("Isabelle proved both Pats3 list universals for arbitrary predicates and inputs.")
        print("Isabelle proved the implicit and empty set laws, ordered list projection and test66 = {2}.")
        print("Isabelle proved test58 TYPE('a) for every type.")
        print("Isabelle proved agreement for test 51 iff the set is finite or the list is empty.")


def set_profiles(work, src):
    """Read the source constraints before the prover backends erase methods."""
    examples = [("ident_backend/basic_exprs", ("test48", "test49", "test50", "test51", "test53")),
                ("backends/exps", ("test82", "test83", "test84")), ("backends/sets", ("s1",))]
    decls = []
    for source, names in examples:
        lines = (src / f"tests/{source}.lem").read_text(encoding="utf-8").splitlines()
        for name in names:
            decl, = (line for line in lines if line.startswith(f"let {name} "))
            decls.append(decl)
    path = work / "collectiontypes.lem"
    path.write_text("open import Pervasives_extra\n" + "\n".join(decls), encoding="utf-8")
    env = dict(os.environ, LEMLIB=str(src / "library"))
    printed = run(src / "lem", "-wl", "ign", "-print_env", path, cwd=work, env=env, text=True)
    block = printed.split("module Collectiontypes = struct\n")[1].split("\nend", 1)[0]
    singles = ("s1", "test48", "test49", "test53", "test82", "test83", "test84")
    expected = {key: "forall 'a. (Basic_classes.SetType 'a) => set 'a" for key in singles}
    pair = "forall 'a 'b. (Basic_classes.SetType 'a) (Basic_classes.SetType 'b) => "
    expected["test50"] = pair + "set ('a * 'b)"
    expected["test51"] = pair + "(set 'a) -> (list 'b) -> set ('a * 'b)"
    actual = dict(val.strip().split(" : ", 1) for val in " ".join(block.split()).split("val ")[1:])
    if actual != expected:
        raise ValueError(f"unexpected class constraints for pinned collections: {actual}")
    return actual


def whole(work, src):
    """Check original do and collection bodies under the full import closure."""
    from concurrent.futures import ThreadPoolExecutor
    from checkpoint import compiled_standard
    from coverage import TARGETS, driver_environment, reference as upstream

    run("make", "bin/lem", cwd=src)
    profiles = set_profiles(work, src)
    env = driver_environment(work, coverage=True)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard",
        "+Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Thms",
        "+Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms",
        "+Silmaril.Logic.Lem.Datatype.Source.Expression.Standard")
    run("lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
        "tests/lem/sugar/Qualified.lean")
    helper = Path("tests/lem/sugar/Reading.lean")
    output = work / helper.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    run("lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
        "-o", output, helper, env=env)
    cmd = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
           *compiled_standard(work), "--run", Path(__file__).resolve().parent / "sugar/Whole.lean"]
    files = {p.stem.capitalize(): p.relative_to(src).as_posix() for p in (src / "library").glob("*.lem")}
    root = "tests/ident_backend/do_notation.lem"

    revision = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))

    def selected(t):
        ref, _ = upstream(src, root, t)
        modules = ref.get("modules", [])
        if not ref.get("emitted") or modules.count("Do_notation") != 1 or len(set(modules)) != 29:
            raise ValueError(f"unexpected Do_notation closure on {t}")
        imports = sorted(files[k] for k in modules if k != "Do_notation")
        report = json.loads(run(*cmd, src, t, *imports, env=env))
        if report["readBodies"] != 90:
            raise ValueError(f"unexpected saved body count on {t}")
        report.update(target=t, dependencies=imports, lem=REV, silmaril=revision, dirty=dirty,
                      compilerSetProfiles=profiles)
        for name, outcome in report["wholeRoots"].items():
            check, _ = upstream(src, name, t)
            if "modules" in check:
                used = sorted(files[k] for k in check.pop("modules") if k != Path(name).stem.capitalize())
                if used != imports:
                    raise ValueError(f"unexpected imports for {name} on {t}")
            report["wholeRoots"][name] = {"lean": outcome, "upstream": check}
        return report

    with ThreadPoolExecutor(2) as pool:
        for row in pool.map(selected, TARGETS):
            print(json.dumps(row, sort_keys=True), flush=True)


def check(work, remote, with_reference=False, hol=None, isabelle=False, with_imports=False):
    src = fetch(work, remote)
    collections, logical, certified = backend_examples(src)
    cons, = re.findall(r"^let test8 = .+$", (src / "tests/backends/exps.lem").read_text(encoding="utf-8"), re.M)
    text = (src / "tests/ident_backend/basic_exprs.lem").read_text(encoding="utf-8")
    lines = []
    for n in TESTS:
        line, = re.findall(rf"^let test{n}\b.*$", text, flags=re.M)
        lines.append(line)
    patterns, pair_queries = pattern_examples(src)
    # Test 58 quantifies over a type parameter. Check it against Unused.src
    # below and leave it out of the ground interpreter.
    executable = [line for n, line in zip(TESTS, lines, strict=True) if n != 58]
    source = json.dumps(PRELUDE + "\n".join(executable) + CLAIMS)
    basic = "\n".join(lines[n - TESTS.start] for n in (48, 49, 50, 51, 53, 62))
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
#guard (Sugar.Standard.Logical.Chain.query.val.getLast?.map fun file =>
  file.source.splitOn "\\n" |>.drop 1) == some [{json.dumps(cons)}]
#guard (Sugar.Standard.Logical.Backend.query.val.getLast?.map fun file =>
  String.intercalate "\\n" ((file.source.splitOn "\\n").drop 2)) == some {json.dumps(certified)}
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (checkCollections t collections).toOption == some true && logical.all (needsFull t)

#guard String.intercalate "\\n" ([Sugar.Standard.Logical.Basic.Example.test48, .test49, .test50,
    .test51, .test53, .test62].flatMap fun e =>
    (Sugar.Standard.Logical.Basic.query e).2.val.map Surface.File.source) == {json.dumps(basic)}
#guard Sugar.Standard.Logical.Unused.src.val.map Surface.File.source == [{json.dumps(lines[58 - TESTS.start])}]
#guard (Sugar.Standard.Logical.Projection.query.val.getLast?.map fun file =>
  String.intercalate "\\n" ((file.source.splitOn "\\n").drop 1)) == some {json.dumps(projection)}

private def patterns : String := {json.dumps(patterns)}
#guard Sugar.Standard.Logical.Pats3.query.val.map Surface.File.source == [{json.dumps(pair_queries)}]
#guard [Surface.Target.hol, .isabelle].all fun t => (checkPatterns t patterns).toOption == some true

private def actions : String := {json.dumps(strict)}
private def allSix : String := {json.dumps(monad)}
private def client : String := {json.dumps(client)}
#guard Sugar.MaybeBlock.src.val.map Surface.File.source == [{json.dumps(fifth)}]
#guard Sugar.MaybeBlock.Sixth.source.val.map Surface.File.source == [{json.dumps(sixth)}]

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
    print("14 pinned definitions matched 11 claims and 16 membership probes for both HOL and Isabelle.")
    print("38 backend definitions ran on each target. Tests 30 and 38 matched the source of the logical value theorems.")
    print("Five polymorphic sets and test 62 matched the unsigned source of the logical value theorems.")
    print("Exps test 8 matched the source of the scoped cons value theorem.")
    print("Basic_exprs test 66 matched the source of the exact singleton theorem.")
    print("Basic_exprs test 58 matched the unsigned polymorphic existential.")
    print("Six original Pats3 and Warn quantifiers passed on both targets, including two cross products.")
    print("Pats3 tests 54 and 55 matched the source of the two universal equivalences.")
    print("The unchanged Do_notation client, 3 constructor claims and the numeric list block passed with test imports.")
    print("Test 5 requires the explicit case model and yielded Just (1,1,1). Changing the pattern to 2 reaches the supplied point.")
    if with_imports:
        whole(work, src)
    if with_reference:
        reference(work, src, certified, output.decode("utf-8"), fifth)
        native(work, src, basic, projection, lines[58 - TESTS.start], pair_queries, hol, isabelle)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?")
    parser.add_argument("--reference", action="store_true", help="build Lem and run its OCaml output")
    parser.add_argument("--hol4", type=Path, metavar="HOL", help="include reference replay and HOL4 kernel proofs")
    parser.add_argument("--isabelle", action="store_true", help="include reference replay and Isabelle2026 kernel proofs")
    parser.add_argument("--whole", action="store_true", help="also check the clients with all 28 original imports")
    args = parser.parse_args()
    hol = args.hol4.resolve() if args.hol4 else None
    remote = str(args.repository.resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), remote, args.reference or hol is not None or args.isabelle, hol, args.isabelle, args.whole)

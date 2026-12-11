#!/usr/bin/env python3
"""Compare symbolic vector cases with pinned Lem and probe its OCaml slice helper."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check import URL, fetch, run
from coverage import driver_environment

CASES = b"""
module
meta import Lean.Data.Json
import Silmaril.Logic.Lem.Numeric.Adapter.Tests
meta import Silmaril.Logic.Lem.Numeric.Adapter.Tests
import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
meta import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
open Silmaril.Logic.Lem.Numeric.Adapter
#eval IO.println (Lean.toJson (Tests.referenceCases ++ Standard.Tests.referenceCases, Standard.Tests.productCases)).compress
"""

INDEXED = b"""
module
meta import Lean.Data.Json
import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Tests
meta import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Tests
#eval IO.println (Lean.toJson Silmaril.Logic.Lem.Numeric.Indexed.cases).compress
"""

GROUPED = b"""
module
meta import Lean.Data.Json
import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.GroupedTests
meta import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.GroupedTests
#eval IO.println (Lean.toJson Silmaril.Logic.Lem.Numeric.Adapter.Nominal.GroupedTests.cases).compress
"""

CLASSES = r"""
module
meta import Lean.Data.Json
import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests
meta import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests
import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
meta import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Numeric.Source.Pattern.Tests
meta import Silmaril.Logic.Lem.Numeric.Source.Pattern.Tests
import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
meta import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Tests
meta import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Tests
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
open Silmaril.Logic.Lem Numeric.Adapter.Constrained
open Numeric.Source.PatternTests (edges fixed types aliases)
#eval show IO Unit from do
  let some dir ← IO.getEnv "LEMLIB" | throw (IO.userError "missing LEMLIB")
  let bool ← IO.FS.readFile (dir ++ "/bool.lem")
  let full ← IO.FS.readFile (dir ++ "/basic_classes.lem")
  let num ← IO.FS.readFile (dir ++ "/num.lem")
  let pats := (← IO.FS.readFile (dir ++ "/../tests/ident_backend/basic_pats.lem")).splitOn "\n"
  let vectors := String.intercalate "\n" (pats.take 1 ++ (pats.drop 40).take 5)
  let prelude := (Numeric.Test28.sources.drop 1).take 2
  let basic := full.splitOn "\n"
  let lines := [(5,5), (22,25), (275,278)].flatMap fun (a,b) => (basic.drop (a-1)).take (b+1-a)
  let ss := [("bool.lem", bool), ("basic_classes.lem", String.intercalate "\n" lines)]
  for target in [Surface.Target.hol, .isabelle] do
    let .ok seed := Standard.linkSources target ss
      | throw (IO.userError s!"could not link the equality declarations for {repr target}")
    let clients := Tests.comparisons.map fun (name, text, _, expected) => (name, text, expected)
    let extras := [("rowEq", Tests.rowEq, some [true, false]), ("edges", edges, some [true, false])]
    for (name, text, expected) in extras ++ clients do
      let client := [("client.lem", text)]
      let batch := Integration.run target (client ++ ss)
      let later := (Standard.linkAfter seed client).map fun d => d.development.claims.map Elaboration.Claim.run
      let values := expected.map (List.replicate 22 true ++ ·)
      unless batch.toOption == values && later.toOption == values do
        throw (IO.userError s!"unexpected {repr target} results for {name}: {repr batch}, {repr later}")
    -- Do not force the mathematical profile's noncomputable operations.
    let whole := [("bool.lem", bool), ("basic_classes.lem", full), ("client.lem", edges)]
    let .ok linked := Standard.linkSources target whole (profile := Silmaril.Logic.Lem.Tests.Standard.mathematical target)
      | throw (IO.userError "complete Basic_classes with symbolic pattern failed to link")
    let keys := linked.development.claims.map Elaboration.Claim.key
    unless keys.length == 33 && keys.drop 31 == [["Client", "emptyMiddle"], ["Client", "unequal"]] &&
        (linked.development.world.familyAt ["Client", "edges"]).isSome do
      throw (IO.userError "missing family or closed claims in mathematical link")
    let modules := [("bool.lem", bool), ("basic_classes.lem", full), ("num.lem", num)] ++ prelude
    let .ok lib := Standard.linkSources target modules (profile := Silmaril.Logic.Lem.Tests.Standard.mathematical target)
      | throw (IO.userError "complete Num failed to link")
    let .ok d := Standard.linkAfter lib [("basic_pats.lem", vectors)]
      | throw (IO.userError "original test26–28 failed to link after Num")
    let name := Numeric.Test28.name
    let ty := Core.Ty.arr (Numeric.Vector.vec .bool 3) .nat
    unless d.development.claims.length == 398 &&
        (Shallow.family? d.development (Elaboration.components name) Numeric.Test28.profile).isSome &&
        (d.specialize name [1, 2] [.bool] ty).isOk && !(d.specialize name [3] [.bool] ty).isOk do
      throw (IO.userError "unexpected test28 profile or specialization with complete Num")
  let splits := (Numeric.Test28.sources, Numeric.Test28.projections)
  IO.println (Lean.toJson ((Tests.extracts, Tests.comparisons, Tests.rowEq), [fixed, types, aliases, edges], splits)).compress
"""

PROBE = """
let xs = Vector.make_vector [true; false; true] 3
let () =
  let Vector.Vector supplied = Vector.vector_slice 1 2 xs in
  let Vector.Vector converted = Vector.vector_slice 1 (2 - 1) xs in
  assert (supplied = [|false; true|]);
  assert (converted = [|false|]);
  assert (try ignore (Vector.vector_access 3 xs); false with Invalid_argument _ -> true)
"""


def check_product(name, text, work, translate):
    # The pinned normalizer aborts on a product of variables before a typing decision.
    (work / "demo.lem").write_text(text, encoding="utf-8")
    result = translate("-ident")
    if (result.returncode != 2 or 'types.ml", line 1163' not in result.stderr
            or "Assertion failed" not in result.stderr):
        raise SystemExit(f"{name} unexpected nonlinear Lem result\n{result.stderr}")


def check_patterns(src, work, translate, fixtures):
    fixed, types, aliases, edges = fixtures
    directory = src / "tests/ident_backend"
    for file, fixture, lines in [
        ("basic_pats", fixed, [42, 44]),
        ("basic_type", types, [35, 37, 39, 41, 43, 45, 49, 51]),
        ("basic_typedefs", aliases, [10, 12, 13, 14]),
    ]:
        original = (directory / (file + ".lem")).read_text().splitlines()
        if fixture.splitlines() != [original[i - 1].rstrip() for i in lines]:
            raise SystemExit(f"{file} vector input differs from pinned source")

    pats = (directory / "basic_pats.lem").read_text().splitlines()
    for source, error in [
        (fixed, None), (types, None), (aliases, None),
        (edges.split("assert")[0], None), (edges, "assertion contains free type variables"),
        (pats[45], "Num.Numeral vector"), ("\n".join(pats[47:52]), "Num.Numeral vector"),
    ]:
        (work / "demo.lem").write_text(source, encoding="utf-8")
        result = translate("-ident")
        if result.returncode != int(error is not None) or (error and error not in result.stderr):
            raise SystemExit(f"unexpected pattern fixture result\n{result.stderr}")
    print("14 original bindings, 7 Lem pattern/type decisions, full Basic_classes with edges: "
          "33 closed claims linked per target (mathematical claims not evaluated)")


def check_test28(src, work, fixtures):
    files, probes = fixtures
    files = dict(files)
    pats = (src / "tests/ident_backend/basic_pats.lem").read_text().splitlines()
    num = (src / "library/num.lem").read_text().splitlines()
    prelude = (src / "library/pervasives.lem").read_text().splitlines()[2].split()
    extra = (src / "library/pervasives_extra.lem").read_text().splitlines()[2].rstrip()
    original = pats[0] + "\n" + pats[44]
    nums = [33, 34, 35, 233, 234, 236, 239, 240, 241]
    if ("Num" not in prelude[2:] or files != {
            "num.lem": "\n".join(num[i-1].rstrip() for i in nums),
            "pervasives.lem": " ".join(prelude[:2] + ["Num"]),
            "pervasives_extra.lem": extra, "basic_pats.lem": original}):
        raise SystemExit("test28, numeral declarations or re-exports differ from pinned sources")

    def check(text, flags, status, diagnostic):
        (work / "basic_pats.lem").write_text(text, encoding="utf-8")
        result = subprocess.run([src / "bin/lem", *flags, "basic_pats.lem"], cwd=work,
                                env=dict(os.environ, LEMLIB=str(src / "library")), timeout=60,
                                capture_output=True, text=True)
        if result.returncode != status or diagnostic not in result.stderr:
            raise SystemExit(f"unexpected test28 result {flags}\n{result.stderr}")
        return " ".join(result.stdout.split())

    # Use the actual library and all preceding declarations for the reference.
    warning = "could not compile the following list of patterns: '[| x y |]'"
    prefix = check("\n".join(pats[:45]), ["-ident", "-print_env"], 0, warning)
    domain = "forall ''a ''b 'a. (vector 'a (''b + ''a)) -> "
    if f"val test28 : {domain}nat " not in prefix:
        raise SystemExit("pinned independent lengths changed for test28")
    env = check(original + "\n" + probes, ["-ident", "-print_env"], 0, warning)
    for name, scheme in [
            ("left", domain + "vector 'a ''b"),
            ("right", domain + "vector 'a ''a"),
            ("middle", "forall ''a ''b ''c 'a. (vector 'a (''c + (''b + ''a))) -> vector 'a ''b")]:
        if f"val {name} : {scheme} " not in env:
            raise SystemExit(f"pinned independent lengths changed for {name}")
    check(original + "\nlet n : nat = test28 [|true;false|]", ["-ident"], 1,
          "unconstrained polymorphic let expression")
    check("\n".join(pats), ["-ident"], 1, "Num.Numeral vector")
    check(original, ["-hol"], 1, "unimplemented feature Recursive function with nvars")
    check(original, ["-isa"], 0, warning)
    if "[| x y |]" not in (work / "Basic_pats.thy").read_text():
        raise SystemExit("pinned Isabelle output no longer leaves the pattern in place")
    print("test26–28 linked after full Num on both targets with 398 closed claims (unevaluated). "
          "test28 and three projections agree with pinned schemes. Ambiguous call rejected. "
          "Pinned HOL errors and Isabelle leaves the pattern uncompiled.")


def check_indexed(src, work):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Tests")
    cases = json.loads(run("lake", "env", "lean", "--stdin", input=INDEXED))
    schemes = {
        "basic": "forall ''n. (vector bool ''n) -> Nodes.t4 ''n",
        "bareE": "forall ''a. (vector bool ''a) -> Nodes.t3 ''a",
        "bareF": "forall ''a. (Nodes.t3 ''a) -> Nodes.t4 ''a",
        "alias": "forall ''a. (vector bool ''a) -> Nodes.N.t3 ''a",
        "lists": "forall ''n 'a. (vector (list 'a) ''n) -> Nodes.pack 'a ''n",
        "phantom": "forall ''n ''p 'a. (vector 'a ''n) -> Nodes.pack 'a ''n ''p",
        "sumField": "forall ''n ''p 'a. (Nodes.tag (''n + ''p) 'a) -> Nodes.pack 'a ''n ''p",
        "shiftField": "forall ''n ''p 'a. (Nodes.tag (1 + ''n) 'a) -> Nodes.pack 'a ''n ''p",
        "scale": "forall ''n. (vector bool (''n * 2)) -> vector bool (''n * 2)",
        "hidden": "forall ''a ''n ''p 'a. (vector 'a ''n) -> Nodes.pack 'a ''n ''p",
        "noRange": "forall ''n ''p 'a. (vector 'a ''n) -> Nodes.pack 'a ''n ''p",
        "nominal": "forall ''i ''j 'a 'b. (vector 'a ''i) -> (Nodes.tag ''j 'b) -> Nodes.tag ''j 'b",
        "symbolicFlat": "forall ''n. bool -> Nodes.t ''n",
        "symbolicPair": "forall ''n. bool -> Nodes.t ''n",
        "symbolicRow": "forall ''i ''j 'a. (vector bool ''j) -> 'a -> (vector bool ''i) -> Nodes.box ''i 'a ''j",
        "qualifiedBound": "forall ''n 'a. Tag 'a => vector 'a ''n -> box ''n 'a ''n",
        "qualifiedRow": "forall ''n 'a. Tag 'a; ''n >= 1 => vector 'a ''n -> box ''n 'a ''n",
        "joint": "forall ''i ''j 'a 'b. (vector 'a ''i) -> (vector 'b ''j) -> Nodes.tag ''j 'b",
        "operand": "forall ''i 'a. (vector 'a ''i) -> (vector 'a ''i) -> Nodes.tag ''i 'a",
        "noResult": "forall ''i 'a. (vector 'a ''i) -> (vector 'a ''i) -> vector 'a ''i",
        "partial": "forall ''k ''n 'a 'b. (vector 'a ''k) -> (vector 'b ''n) -> vector 'a ''k",
    }
    for tag in ("E", "F"):
        schemes["eta" + tag] = schemes["bare" + tag]
    for name in ("nominal", "joint"):
        schemes[name + "Typed"] = schemes[name]
    original = (src / "tests/ident_backend/basic_type.lem").read_text().splitlines()
    differences = set()
    for name, (inputs, (accepted, observations)) in cases:
        if name == "basic" and inputs[0][1].splitlines() != original[6:9]:
            raise SystemExit("indexed declarations differ from pinned basic_type")
        for filename, text in inputs:
            (work / filename).write_text(text, encoding="utf-8")
        if accepted != (observations is not None):
            differences.add(name)
        for target in ("-ident", "-hol", "-isa"):
            result = subprocess.run(
                [src / "bin/lem", target, "-print_env", "-wl", "ign", *(f for f, _ in inputs)],
                cwd=work, env=dict(os.environ, LEMLIB=str(src / "library")),
                timeout=60, capture_output=True, text=True,
            )
            if not accepted:
                size_error = name in ("sum", "shift", "clash", "sizeConflict", "bareNested")
                error = "numeric expression mismatch" if size_error else "type mismatch"
                error = "Type error: " + error
            else:
                error = "unimplemented feature Recursive function with nvars" if target == "-hol" else ""
            if result.returncode != int(bool(error)) or error not in result.stderr:
                raise SystemExit(f"{name} unexpected {target} result\n{result.stderr}")
            if target == "-ident" and name in schemes:
                if "val mk : " + schemes[name] not in " ".join(result.stdout.split()):
                    raise SystemExit(f"{name} unexpected inferred scheme")
            if target == "-isa" and name == "lists":
                theory = (work / "Client.thy").read_text()
                if "('a list),_)vector" not in theory or "Pack (Tag x)" not in theory:
                    raise SystemExit("pinned Isabelle application or erased width changed")
    if differences != {"hidden", "noRange", "sum", "shift", "qualifiedBound"}:
        raise SystemExit(f"unexpected indexed acceptance differences {sorted(differences)}")
    print(f"{len(cases)} two-file indexed clients on both Standard targets, "
          f"{len(differences)} expected typing differences, both pinned printers checked")


def check_grouped(src, work):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Numeric.Adapter.Nominal.GroupedTests")
    cases = json.loads(run("lake", "env", "lean", "--stdin", input=GROUPED))
    zero = {"zero", "scalarZero"}
    if not zero.issubset(name for name, _ in cases):
        raise SystemExit("missing zero-width constructor comparison")
    for name, (inputs, observations) in cases:
        args = []
        for filename, source in inputs:
            (work / filename).write_text(source, encoding="utf-8")
            args.extend(["-i", filename])
        # Input-only mode exercises each target's typechecker. The pinned
        # HOL printer can hang when emitting a fixed-size constructor.
        for target in ("-ident", "-hol", "-isa"):
            p = subprocess.run([src / "bin/lem", target, "-print_env", "-wl", "ign", *args],
                               cwd=work, env=dict(os.environ, LEMLIB=str(src / "library")),
                               capture_output=True, timeout=60, text=True)
            if name in zero:
                error = "= 0 is required by let definition but not implied by val specification"
                if observations is None or p.returncode != 1 or error not in p.stderr:
                    raise SystemExit(f"{name} unexpected {target} zero-width result\n{p.stderr}")
            elif observations is None:
                error = {"width": "Constraints, including", "sharedWidth": "Constraints, including",
                         "shadow": "unbound field name"}.get(
                    name, "type mismatch: application expression")
                if p.returncode != 1 or f"Type error: {error}" not in p.stderr:
                    raise SystemExit(f"{name} expected a {target} {error} error\n{p.stderr}")
            else:
                result = "Nodes.t 1"
                if name in ("rows", "partial", "inferred"):
                    result = "Nodes.packet 1 bool 2"
                if name in ("operands", "indexed"):
                    result = "Nodes.box 1 bool 2"
                if name == "inferredPrefix":
                    result = "Nodes.box 2 bool"
                if p.returncode or f"val q : {result}" not in map(str.strip, p.stdout.splitlines()):
                    raise SystemExit(f"{name} missing grouped result at {target}\n{p.stderr}")
    print(f"{len(cases)} indexed constructor clients on both Standard targets, "
          f"{len(zero)} expected zero-width differences from pinned input-only checking")


def check_classes(src, work, translate):
    module = "+Silmaril.Logic.Lem.Numeric.Adapter.Constrained"
    run("lake", "build", "--wfail", module + ".Tests", module + ".Integration",
        "+Silmaril.Logic.Lem.Numeric.Source.Pattern.Tests", "+Silmaril.Logic.Lem.Numeric.Shallow.Test28.Tests")
    (extracts, (cases, row_eq)), (fixtures, splits) = json.loads(
        run("lake", "env", "lean", "--stdin", input=CLASSES.encode(),
            env=dict(driver_environment(work), LEMLIB=str(src / "library")))
    )
    check_patterns(src, work, translate, fixtures)
    check_test28(src, work, splits)
    bools = (src / "library/bool.lem").read_text().splitlines()
    basic = (src / "library/basic_classes.lem").read_text().splitlines()
    pinned = [bools[14:19] + bools[104:110], basic[21:25], basic[274:278]]
    if extracts != ["\n".join(line.rstrip() for line in part) for part in pinned]:
        raise SystemExit("the class fixtures differ from pinned Bool or Basic_classes")
    differences = set()
    for name, (text, (upstream, expected)) in cases:
        (work / "demo.lem").write_text(text, encoding="utf-8")
        result = translate("-ident")
        if result.returncode != int(not upstream) or (not upstream and "Type error" not in result.stderr):
            raise SystemExit(f"{name} unexpected Lem result\n{result.stderr}")
        if upstream != (expected is not None):
            differences.add(name)
    if differences != {"weakIndex", "sliceCall"}:
        raise SystemExit(f"unexpected class acceptance differences {sorted(differences)}")
    check_product("rowEq", row_eq, work, translate)
    print(f"{len(cases)} class comparisons, {len(differences)} expected differences, "
          "rowEq checked separately (pinned normalization abort), "
          "22 Bool assertions on both targets with Standard.linkSources and linkAfter")


def check(work, remote):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Numeric.Adapter.Tests",
        "+Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests")
    cases, products = json.loads(run("lake", "env", "lean", "--stdin", input=CASES))
    original = (src / "tests/ident_backend/basic_type.lem").read_text().splitlines()
    differences = set()

    def translate(target, *flags):
        return subprocess.run(
            [src / "bin/lem", target, *flags, "-wl", "ign", "demo.lem"], cwd=work,
            env=dict(os.environ, LEMLIB=str(src / "library")), timeout=60,
            capture_output=True, text=True,
        )

    for name, (text, (upstream, embedded)) in cases:
        if name in ("implicit", "annotated"):
            bindings = ("test11", "test14", "test15", "test16", "test19")
        elif name in ("test11", "test19"):
            bindings = (name,)
        else:
            bindings = ()
        for ident in bindings:
            binding = next(line for line in original if line.startswith(f"let {ident} "))
            if binding.rstrip() not in text.splitlines():
                raise SystemExit(f"{ident} differs from the pinned binding in {name}")
        (work / "demo.lem").write_text(text, encoding="utf-8")
        result = translate("-ident")
        if result.returncode != int(not upstream) or (not upstream and "Type error" not in result.stderr):
            raise SystemExit(f"{name} unexpected Lem result\n{result.stderr}")
        if upstream != embedded:
            differences.add(name)
        if name == "middle":
            result = translate("-ocaml")
            if result.returncode != 1 or "does not contain constant 'Vector.vector_slice'" not in result.stderr:
                raise SystemExit(f"unexpected OCaml translation result\n{result.stderr}")
    if differences != {"atEnd", "nth", "cut", "pick", "test19", "annotated",
                        "sumIndex", "sumSlice", "sumCall", "scaledIndex"}:
        raise SystemExit(f"unexpected acceptance differences {sorted(differences)}")

    # A checked element type and the emitted result type disagree. Inspect the
    # definition itself, since the preceding comment preserves the source val.
    head, = [text for name, (text, _) in cases if name == "head"]
    (work / "demo.lem").write_text(head, encoding="utf-8")
    result = translate("-isa", "-print_env")
    signatures = [s.strip() for s in result.stdout.splitlines() if s.strip().startswith("val head :")]
    if result.returncode or signatures != ["val head : forall 'a ''w. (vector 'a ''w) -> 'a"]:
        raise SystemExit(f"unexpected source type for head\n{result.stderr}")
    theory = " ".join((work / "Demo.thy").read_text().split())
    if r"definition head :: \<open>('a,_)vector \<Rightarrow>('a,_)vector \<close>" not in theory:
        raise SystemExit("pinned Isabelle result type of vector access changed")

    accepted = 0
    for name, (text, embedded) in products:
        check_product(name, text, work, translate)
        accepted += embedded
    print(f"{len(products)} product cases abort in pinned normalization, "
          f"Standard accepts {accepted} and rejects {len(products) - accepted}")

    lib = src / "ocaml-lib"
    (lib / "probe.ml").write_text(PROBE, encoding="utf-8")
    run("ocamlc", "-o", "probe", "nat_num.mli", "nat_num.ml", "vector.mli", "vector.ml",
        "probe.ml", cwd=lib)
    run(lib / "probe", cwd=lib)
    print(f"{len(cases)} cases, {len(differences)} expected acceptance differences, OCaml probes passed")
    check_indexed(src, work)
    check_grouped(src, work)
    check_classes(src, work, translate)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/numeric.py [LEM_GIT_REPOSITORY]")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL)

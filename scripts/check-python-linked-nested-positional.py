# SPDX-License-Identifier: MIT
"""Compare prepared nested positional operands with CPython 3.13.5."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


EQUALITY = runpy.run_path(str(Path(__file__).with_name("check-python-linked-equality.py")))
STOCK = EQUALITY["STOCK"]
PRIOR = STOCK["PRIOR"]
SUITE = STOCK["SUITE"]
INTAKE = STOCK["INTAKE"]
LEAN = EQUALITY["LEAN"] + """
private def nestedPrefix (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let check (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := Seeded.stockTypeSeed (Seeded.stockObjectSeed (Seeded.legacySeed placement))
    let initial := Seeded.callbackSession space startingHeap
    let (_, state) := runPrefix compiled.table 256 (.ready initial compiled.instructions)
    let .finished session .normal := state | return false
    let seeded := Seeded.run space compiled startingHeap
    return reachedHeap session.heap 1 && reachedHeap seeded.heap 1 && seeded.completion.isOk &&
      seeded.residual.builtins == space.builtins && seeded.calls.all (·.observation.caught.isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) ==
        [("test_object_class", .ok .none)]
  return check .builtin && check .preamble

private def outsidePrepared (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let space := Seeded.stockTypeSeed (Seeded.stockObjectSeed (Seeded.legacySeed .builtin))
  let initial := Seeded.callbackSession space startingHeap
  let (_, state) := runPrefix compiled.table 256 (.ready initial compiled.instructions)
  let .finished session (.executorFault .unsupportedPreparedCall) := state | return false
  let seeded := Seeded.run space compiled startingHeap
  return reachedHeap session.heap 2 && reachedHeap seeded.heap 2 &&
    seeded.completion == .error (.directCallFault .unsupportedPreparedCall) &&
    (session.globals "tail").isNone && (seeded.residual.lookupGlobal "tail").isNone &&
    seeded.residual.builtins == space.builtins &&
    seeded.calls.map (fun call => (call.callee, call.observation.result)) ==
      [("object", .ok (.stockObject ⟨1⟩))]
"""


def cases(upstream):
    builtin, preamble = PRIOR["pinned_helpers"](upstream)
    placements = ((builtin, False), (preamble, True))
    path = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
    source = SUITE["pinned_source"](upstream, path,
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:5]) + "\ntest_object_class()\n"
    for helpers, placement in placements:
        result, scope, calls = EQUALITY["execute"](prefix, helpers, placement, supply_type=True)
        assert result is None and calls == [(object, object)] * 2 and callable(scope["test_object_class"])
    yield prefix, """#guard nestedPrefix pythonSource
#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""
    yield "".join(lines[:7]), "#guard (compile pythonSource).isOk"
    yield "".join(lines[:8]), "#guard (compile pythonSource).isOk"
    for fixture in ("".join(lines[:9]), source):
        yield fixture, """#guard match compile pythonSource with
  | .error (.source (.functionBody .expressionShape)) => true
  | _ => false"""

    controls = [
        ("query = type\ntype = 0\n", "___assertEqual(query(a), object)", True, None, None,
         [(object, object)], ['("query", .stockTypeClass)', '("type", .int 0)']),
        ("", "absent(type(first), later)", False, ("name", "absent"), '.nameError "absent"', [], []),
        ("", "___assertEqual(earlier, type(first))", False, ("name", "earlier"), '.nameError "earlier"', [], []),
        ("", "___assertEqual(type(first), later)", False, ("name", "type"), '.nameError "type"', [], []),
        ("type = 0\n", "___assertEqual(type(first, second), later)", True,
         ("name", "first"), '.nameError "first"', [], ['("type", .int 0)']),
        ("type = 0\n", "___assertEqual(type(a, missing), later)", True,
         ("name", "missing"), '.nameError "missing"', [], ['("type", .int 0)']),
        ("type = 0\n", "___assertEqual(type(a), later)", True,
         ("type", "'int' object is not callable"), ".notCallable", [], ['("type", .int 0)']),
        ("___assertEqual = 0\n", "___assertEqual(type(a), later)", True,
         ("name", "later"), '.nameError "later"', [], ['("___assertEqual", .int 0)']),
        ("", "___assertEqual(type(a, a), later)", True,
         ("type", "type() takes 1 or 3 arguments"), ".typeArity 2", [], []),
    ]
    for setup, expression, supply, expected, error, recorded, bindings in controls:
        fixture = (setup + "prior = object()\ndef exercise():\n    a = object()\n    " + expression +
                   "\nexercise()\ntail = 9\n")
        for helpers, placement in placements:
            status, scope, calls = EQUALITY["execute"](fixture, helpers, placement, supply_type=supply)
            assert status == expected and calls == recorded
            assert type(scope["prior"]) is object and scope.get("tail") == (9 if expected is None else None)
            if setup.startswith("query"):
                assert scope["query"] is type and scope["type"] == 0
        ordinary = ".normal" if error is None else f".raised ({error})"
        seeded = ".ok .none" if error is None else f".error (.raised (.runtime ({error})))"
        bindings = ", ".join(['("prior", .stockObject ⟨1⟩)', *bindings])
        yield fixture, (f"#guard linkedEquality pythonSource true ({ordinary}) ({seeded}) [{bindings}] "
                        f"{str(supply).lower()}")

    fixture = """prior = object()
def inner(value):
    return object
def exercise():
    a = object()
    ___assertEqual(inner(a), object)
exercise()
tail = 9
"""
    for helpers, placement in placements:
        status, scope, calls = EQUALITY["execute"](fixture, helpers, placement, supply_type=True)
        assert status is None and scope["tail"] == 9 and calls == [(object, object)]
    yield fixture, "#guard outsidePrepared pythonSource"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == SUITE["UPSTREAM_REVISION"]
    fixtures = list(cases(args.upstream))
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        INTAKE["check_lean_batch"](fixture, fixture.with_suffix(".lean"), fixtures, LEAN,
                                   extra_imports=STOCK["IMPORTS"])
    print(json.dumps({"cpython": "3.13.5", "controls": len(fixtures) - 5, "matched_pin_prefix": 5,
                      "next_compile_rejection": 9}))

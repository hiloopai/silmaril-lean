# SPDX-License-Identifier: MIT
"""Compare linked stock-object inequality and the pinned truth helper with CPython."""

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
LEAN = STOCK["LEAN"] + """
private def supplyTruth (space : Namespace) (placement : Seeded.SeedPlacement) : Namespace :=
  match placement with
  | .builtin => { space with builtins := ("___assertTrue", .helper .assertTrue) :: space.builtins }
  | .preamble => space.bindGlobal "___assertTrue" (.helper .assertTrue)

private def inequalityRun (source : Source.Module) (callee : String) (objects : Nat)
    (supply : Bool) (ordinary : Completion) (seeded : Except Seeded.ModuleFailure Unit)
    (bindings : Bindings) (calls : List (String × Result)) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let check (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := Seeded.stockTypeSeed (Seeded.stockObjectSeed (Seeded.legacySeed placement))
    let space := if supply then supplyTruth space placement else space
    let (_, state) := runPrefix compiled.table 256
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished session status := state | return false
    let reached := Seeded.run space compiled startingHeap
    return status == ordinary && reached.completion == seeded &&
      reachedHeap session.heap objects && reachedHeap reached.heap objects &&
      session.lists == .empty && reached.lists == .empty &&
      reached.residual.builtins == space.builtins &&
      (session.globals callee).isSome && (reached.residual.lookupGlobal callee).isSome &&
      bindings.all (fun (name, value) => (session.globals name).map Seeded.seededValue == some value &&
        reached.residual.lookupGlobal name == some value) &&
      (session.globals "tail").isSome == (seeded.isOk && callee == "exercise") &&
      (reached.residual.lookupGlobal "tail").isSome == (seeded.isOk && callee == "exercise") &&
      reached.calls.all (·.observation.caught.isNone) &&
      reached.calls.map (fun call => (call.callee, call.observation.result)) == calls
  return check .builtin && check .preamble

#guard match Core.Closure.Value.stockObjectNe startingHeap (.stockObject ⟨0⟩) (.stockObject ⟨0⟩) with
  | .error .unsupportedStockComparisonOperands => true
  | _ => false
"""


def cases(upstream):
    builtin, preamble = PRIOR["pinned_helpers"](upstream, ("___assertTrue",))
    placements = ((builtin, False), (preamble, True))
    path = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
    source = SUITE["pinned_source"](upstream, path,
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:8]) + "\n" + lines[-1]
    for helpers, placement in placements:
        status, scope, calls = EQUALITY["execute"](prefix, helpers, placement, supply_type=True)
        assert status is None and calls == [(object, object), (object, object), (True,)]
        assert callable(scope["test_object_class"])
    yield prefix, """#guard inequalityRun pythonSource "test_object_class" 2 true .normal (.ok ())
  [] [("test_object_class", .ok .none)]
#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""

    controls = [
        ("", "___assertTrue(alias != a)", True, ("assert", (False,)),
         ".assertionBoolean false", [(False,)], []),
        ("", "___assertTrue(a != a)", True, ("assert", (False,)),
         ".assertionBoolean false", [(False,)], []),
        ("saved = ___assertTrue\n___assertTrue = 7\n", "a = b\n    saved(alias != a)",
         True, None, None, [(True,)], ['("saved", .helper .assertTrue)', '("___assertTrue", .int 7)']),
        ("", "___assertTrue(left != right)", False, ("name", "___assertTrue"),
         '.nameError "___assertTrue"', [], []),
        ("___assertTrue = 7\n", "___assertTrue(left != right)", True, ("name", "left"),
         '.nameError "left"', [], ['("___assertTrue", .int 7)']),
        ("", "a = 7\n    ___assertTrue(a != right)", True, ("name", "right"),
         '.nameError "right"', [], []),
        ("___assertTrue = 7\n", "___assertTrue(a != b)", True, ("type", "'int' object is not callable"),
         ".notCallable", [], ['("___assertTrue", .int 7)']),
        ("", "___assertTrue(a != b, missing)", True, ("name", "missing"), '.nameError "missing"', [], []),
        ("", "___assertTrue(a != b, b)", True,
         ("type", "___assertTrue() takes 1 positional argument but 2 were given"), ".positionalArity 1 2", [], []),
    ]
    for setup, body, supply, expected, error, records, bindings in controls:
        fixture = (setup + "prior = object()\ndef exercise():\n    a = object()\n    alias = a\n"
                   "    b = object()\n    " + body + "\nexercise()\ntail = 9\n")
        for helpers, placement in placements:
            if not supply:
                helpers = {name: value for name, value in helpers.items() if name != "___assertTrue"}
            result, scope, calls = EQUALITY["execute"](fixture, helpers, placement, supply_type=True)
            assert result == expected and calls == records, (body, result, calls)
            assert type(scope["prior"]) is object and scope.get("tail") == (9 if expected is None else None)
            if setup.startswith("saved"):
                assert scope["saved"] is helpers["___assertTrue"] and scope["___assertTrue"] == 7
        ordinary = ".normal" if error is None else f".raised ({error})"
        if error is None:
            call = ".ok .none"
        elif expected[0] == "assert":
            call = ".error (.raised (.assertionError (.boolean false)))"
        else:
            call = f".error (.raised (.runtime ({error})))"
        outcome = ".ok ()" if error is None else f"({call} : Result).map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall"
        reached = ['("prior", .stockObject ⟨1⟩)', *bindings]
        if error is None:
            reached.append('("tail", .int 9)')
        yield fixture, f"""#guard inequalityRun pythonSource "exercise" 3 {str(supply).lower()}
  ({ordinary}) ({outcome}) [{", ".join(reached)}]
  [("object", .ok (.stockObject ⟨1⟩)), ("exercise", {call})]"""

    fixture = """def exercise():
    a = object()
    b = 7
    ___assertTrue(a != b)
exercise()
"""
    for helpers, placement in placements:
        status, _, calls = EQUALITY["execute"](fixture, helpers, placement, supply_type=True)
        assert status is None and calls == [(True,)]
    yield fixture, """#guard inequalityRun pythonSource "exercise" 1 true
  (.executorFault .unsupportedStockComparisonOperands) (.error (.directCallFault .unsupportedStockComparisonOperands))
  [] []"""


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
    print(json.dumps({"cpython": "3.13.5", "pin_prefix": 8, "controls": len(fixtures) - 1}))

# SPDX-License-Identifier: MIT
"""Compare linked stock hasattr and the pinned false helper with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


INEQUALITY = runpy.run_path(str(Path(__file__).with_name("check-python-linked-stock-inequality.py")))
EQUALITY = INEQUALITY["EQUALITY"]
STOCK = INEQUALITY["STOCK"]
LEAN = INEQUALITY["LEAN"] + """
private def attrSpace (placement : Seeded.SeedPlacement) (helper builtin : Bool) : Namespace :=
  let space := supplyTruth (Seeded.stockTypeSeed (Seeded.stockObjectSeed (Seeded.legacySeed placement))) placement
  let space := if builtin then { space with builtins := ("hasattr", .builtin .hasattr) :: space.builtins } else space
  if helper then
    match placement with
    | .builtin => { space with builtins := ("___assertFalse", .helper .assertFalse) :: space.builtins }
    | .preamble => space.bindGlobal "___assertFalse" (.helper .assertFalse)
  else space

private def attrRun (source : Source.Module) (entry : String) (helper builtin : Bool)
    (ordinary : Completion) (seeded : Except Seeded.ModuleFailure Unit)
    (bindings : Bindings) (calls : List (String × Result)) (classes : Bindings := []) (objects : Nat := 2) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let check (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := attrSpace placement helper builtin
    let space := { space with builtins := classes ++ space.builtins }
    let (_, state) := runPrefix compiled.table 256
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished session status := state | return false
    let reached := Seeded.run space compiled startingHeap
    return status == ordinary && reached.completion == seeded &&
      reachedHeap session.heap objects && reachedHeap reached.heap objects &&
      session.lists == .empty && reached.lists == .empty &&
      reached.residual.builtins == space.builtins &&
      (session.globals entry).isSome && (reached.residual.lookupGlobal entry).isSome &&
      bindings.all (fun (name, value) => (session.globals name).map Seeded.seededValue == some value &&
        reached.residual.lookupGlobal name == some value) &&
      (session.globals "tail").isSome == (seeded.isOk && entry == "exercise") &&
      (reached.residual.lookupGlobal "tail").isSome == (seeded.isOk && entry == "exercise") &&
      reached.calls.all (·.observation.caught.isNone) &&
      reached.calls.map (fun call => (call.callee, call.observation.result)) == calls
  return check .builtin && check .preamble

#guard match Core.Closure.invokeStockHasattr startingHeap [.stockObject ⟨0⟩, .text (Core.Text.ofString "foo")] with
  | .error .unsupportedPreparedCall => true
  | _ => false
#guard match Core.Closure.invokeStockHasattr startingHeap
    [.stockObject ⟨0⟩, .text (Core.Text.ofString "__dict__")] with
  | .error .unsupportedPreparedCall => true
  | _ => false
"""


def cases(upstream):
    basis, preamble = STOCK["PRIOR"]["pinned_helpers"](upstream, ("___assertTrue", "___assertFalse"))
    placements = ((basis, False), (preamble, True))
    path = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
    source = STOCK["SUITE"]["pinned_source"](upstream, path,
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:9]) + "\n" + lines[-1]
    for helpers, placement in placements:
        result, scope, trace = EQUALITY["execute"](prefix, helpers, placement, supply_type=True,
                                                  extra_builtins={"hasattr": hasattr})
        assert result is None and trace == [(object, object), (object, object), (True,), (False,)]
        assert callable(scope["test_object_class"])
    yield prefix, """#guard attrRun pythonSource "test_object_class" true true .normal (.ok ())
  [] [("test_object_class", .ok .none)]
#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""

    # The first complete statement after line 9 is the try block at lines 11–16.
    next_prefix = "".join(lines[:16]) + "\n" + lines[-1]
    for helpers, placement in placements:
        result, _, trace = EQUALITY["execute"](next_prefix, helpers, placement, supply_type=True,
            extra_builtins={"hasattr": hasattr, "AttributeError": AttributeError, "TypeError": TypeError})
        assert result is None and trace == [(object, object), (object, object), (True,), (False,)]
    yield next_prefix, "#guard (compile pythonSource).isOk"
    yield source, "#guard !(compile pythonSource).isOk"

    # The CPython stock class is the only class in the exact object's MRO.
    # Its type dictionary and the observable instance attributes agree.
    instance = object()
    assert type(instance).__mro__ == (object,) and not hasattr(instance, "__dict__")
    assert set(dir(instance)) == set(vars(object))
    assert all(name.startswith("__") for name in vars(object))
    assert all(hasattr(instance, name) for name in vars(object))

    controls = [
        ("", '___assertTrue(hasattr(a, "__class__"))\n    ___assertFalse(hasattr(a, "雪"))',
         True, True, None, None, [(True,), (False,)], []),
        ("", '___assertFalse(hasattr(a, "__class__"))', True, True, ("assert", (True,)),
         ".assertionBoolean true", [(True,)], []),
        ("probe = hasattr\nhasattr = 7\nreject = ___assertFalse\n___assertFalse = 8\n",
         'reject(probe(a, "foo"))', True, True, None, None, [(False,)],
         ['("probe", .builtin .hasattr)', '("hasattr", .int 7)',
          '("reject", .helper .assertFalse)', '("___assertFalse", .int 8)']),
        ("", '___assertFalse(hasattr(missing, "foo"))', False, False, ("name", "___assertFalse"),
         '.nameError "___assertFalse"', [], []),
        ("", '___assertFalse(hasattr(missing, "foo"))', True, False, ("name", "hasattr"),
         '.nameError "hasattr"', [], []),
        ("___assertFalse = 8\n", '___assertFalse(hasattr(missing, later))', True, True, ("name", "missing"),
         '.nameError "missing"', [], ['("___assertFalse", .int 8)']),
        ("hasattr = 7\n", '___assertFalse(hasattr(a, later))', True, True, ("name", "later"),
         '.nameError "later"', [], ['("hasattr", .int 7)']),
        ("hasattr = 7\n", '___assertFalse(hasattr(a, "foo"))', True, True, ("type", "'int' object is not callable"),
         ".notCallable", [], ['("hasattr", .int 7)']),
        ("___assertFalse = 8\n", '___assertFalse(hasattr(a, "foo"))',
         True, True, ("type", "'int' object is not callable"), ".notCallable", [], ['("___assertFalse", .int 8)']),
        ("", "name = 7\n    ___assertFalse(hasattr(a, name))", True, True,
         ("type", "attribute name must be string, not 'int'"), ".integerAttributeName", [], []),
        ("___assertFalse = 8\n", "name = 7\n    ___assertFalse(hasattr(name, name))", True, True,
         ("type", "attribute name must be string, not 'int'"), ".integerAttributeName", [], ['("___assertFalse", .int 8)']),
        ("", "___assertFalse(hasattr(a))", True, True,
         ("type", "hasattr expected 2 arguments, got 1"), ".positionalArity 2 1", [], []),
        ("", 'a = 7\n    ___assertFalse(hasattr(a, "foo"))',
         True, True, None, "profile", [(False,)], []),
        ("", '___assertTrue(hasattr(a, "__repr__"))', True, True, None, "profile", [(True,)], []),
    ]
    for setup, body, helper, builtin, expected, error, records, bindings in controls:
        fixture = (setup + "prior = object()\ndef exercise():\n    a = object()\n    " + body +
                   "\nexercise()\ntail = 9\n")
        for helpers, placement in placements:
            supplied = helpers if helper else {name: value for name, value in helpers.items() if name != "___assertFalse"}
            result, scope, trace = EQUALITY["execute"](fixture, supplied, placement, supply_type=True,
                extra_builtins={"hasattr": hasattr} if builtin else None)
            assert result == expected and trace == records, (body, result, trace)
            assert type(scope["prior"]) is object and scope.get("tail") == (9 if expected is None else None)
            if setup.startswith("probe"):
                assert scope["probe"] is hasattr and scope["reject"] is helpers["___assertFalse"]
        reached = ['("prior", .stockObject ⟨1⟩)', *bindings]
        calls = ['("object", .ok (.stockObject ⟨1⟩))']
        if error == "profile":
            ordinary = ".executorFault .unsupportedPreparedCall"
            outcome = ".error (.directCallFault .unsupportedPreparedCall)"
        else:
            if error is None:
                ordinary, call, outcome = ".normal", ".ok .none", ".ok ()"
                reached.append('("tail", .int 9)')
            else:
                ordinary = f".raised ({error})"
                payload = ".assertionError (.boolean true)" if expected[0] == "assert" else f".runtime ({error})"
                call = f".error (.raised ({payload}))"
                outcome = f"({call} : Result).map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall"
            calls.append(f'("exercise", {call})')
        yield fixture, f"""#guard attrRun pythonSource "exercise" {str(helper).lower()} {str(builtin).lower()}
  ({ordinary}) ({outcome}) [{", ".join(reached)}] [{", ".join(calls)}]"""

    fixture = """prior = object()
def check(a, key):
    ___assertTrue(hasattr(a, key))
def exercise():
    a = object()
    check(a, "__class__")
exercise()
tail = 9
"""
    for helpers, placement in placements:
        result, scope, trace = EQUALITY["execute"](fixture, helpers, placement, supply_type=True,
                                                  extra_builtins={"hasattr": hasattr})
        assert result is None and scope["tail"] == 9 and trace == [(True,)]
    yield fixture, """#guard attrRun pythonSource "exercise" true true .normal (.ok ())
  [("prior", .stockObject ⟨1⟩), ("tail", .int 9)] [("object", .ok (.stockObject ⟨1⟩)), ("exercise", .ok .none)]"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    fixtures = list(cases(args.upstream))
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), fixtures, LEAN,
                                            extra_imports=STOCK["IMPORTS"])
    print(json.dumps({"cpython": "3.13.5", "pin_prefix": 9, "next_construct": [11, 16],
                      "controls": len(fixtures) - 3}))

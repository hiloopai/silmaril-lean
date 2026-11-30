# SPDX-License-Identifier: MIT
"""Check linked equality with both pinned helper placements on CPython 3.13.5."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


STOCK = runpy.run_path(str(Path(__file__).with_name("check-python-stock-object.py")))
PRIOR = STOCK["PRIOR"]
SUITE = STOCK["SUITE"]
INTAKE = STOCK["INTAKE"]
LEAN = STOCK["LEAN"] + """
private def linkedEquality (source : Source.Module) (supplyHelper : Bool)
    (ordinary : Completion) (callback : Result) (bindings : Bindings)
    (supplyType : Bool := false) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let check (space : Namespace) : Bool := Id.run do
    let stock := Seeded.stockObjectSeed space
    let stock := if supplyType then Seeded.stockTypeSeed stock else stock
    let initial := Seeded.callbackSession stock startingHeap
    let (_, state) := runPrefix compiled.table 256 (.ready initial compiled.instructions)
    let .finished session status := state | return false
    let seeded := Seeded.run stock compiled startingHeap
    let outcome := callback.map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall
    return status == ordinary && reachedHeap session.heap 2 &&
      bindings.all (fun (name, value) => (session.globals name).map Seeded.seededValue == some value) &&
      (session.globals "tail").isSome == outcome.isOk &&
      seeded.completion == outcome && reachedHeap seeded.heap 2 &&
      seeded.residual.builtins == stock.builtins && seeded.lists == .empty &&
      bindings.all (fun (name, value) => seeded.residual.lookupGlobal name == some value) &&
      (seeded.residual.lookupGlobal "tail").isSome == outcome.isOk &&
      seeded.calls.all (·.observation.caught.isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) ==
        [("object", .ok (.stockObject ⟨1⟩)), ("exercise", callback)]
  return if supplyHelper then
    [Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all check
  else check .empty

#guard Core.Module.SeededCall.invoke (.helper .assertEqual) [.stockObjectClass, .stockObjectClass] == .ok .none
"""


def execute(source, helpers, preamble, *, supply_type=False, extra_builtins=None):
    arities = {"___assertEqual": ("self", "other"), "___assertTrue": ("self",), "___assertFalse": ("self",)}
    traced = {helpers[name].__code__: arguments for name, arguments in arities.items() if name in helpers}
    builtins = {"object": object, **(extra_builtins or {})}
    if supply_type:
        builtins["type"] = type
    namespace = {"__builtins__": builtins}
    (namespace if preamble else builtins).update(helpers)
    reached_calls = []

    def trace(frame, event, _):
        if event == "call" and frame.f_code in traced:
            reached_calls.append(tuple(frame.f_locals[name] for name in traced[frame.f_code]))
        return trace

    saved = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, "<linked equality>", "exec", dont_inherit=True, optimize=0), namespace)
    except NameError as error:
        result = ("name", error.name)
    except TypeError as error:
        result = ("type", error.args[0])
    except AssertionError as error:
        result = ("assert", error.args)
    else:
        result = None
    finally:
        sys.settrace(saved)
    return result, namespace, reached_calls


def cases(upstream):
    builtin, preamble = PRIOR["pinned_helpers"](upstream)
    placements = ((builtin, False), (preamble, True))
    path = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
    source = SUITE["pinned_source"](upstream, path,
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    prefix = "".join(source.splitlines(keepends=True)[:4])
    invoked = prefix + "\ntest_object_class()\n"
    for helpers, placement in placements:
        result, namespace, calls = execute(invoked, helpers, placement)
        assert result is None and calls == [(object, object)] and callable(namespace["test_object_class"])
    yield invoked, "#guard pinWithStock pythonSource"

    controls = [
        ("saved = ___assertEqual\n___assertEqual = 7\n", "saved(a.__class__, object)\n    saved(5, 5)",
         True, None, None, [(object, object), (5, 5)], [
             '("saved", .helper .assertEqual)', '("___assertEqual", .int 7)']),
        ("", "___assertEqual(receiver.__class__, missing)",
         False, ("name", "___assertEqual"), '.nameError "___assertEqual"', [], []),
        ("___assertEqual = 7\n", "___assertEqual(receiver.__class__, missing)",
         True, ("name", "receiver"), '.nameError "receiver"', [], ['("___assertEqual", .int 7)']),
        ("___assertEqual = 7\n", "___assertEqual(a.__class__, missing)",
         True, ("name", "missing"), '.nameError "missing"', [], ['("___assertEqual", .int 7)']),
        ("___assertEqual = 7\n", "___assertEqual(a.__class__, object)",
         True, ("type", "'int' object is not callable"), ".notCallable", [], ['("___assertEqual", .int 7)']),
        ("", "___assertEqual(4, 5)", True, ("assert", ((4, 5),)), ".unequalIntegers 4 5", [(4, 5)], []),
        ("", "___assertEqual(a.__class__)", True, ("type", "___assertEqual() missing 1 required positional argument: 'other'"),
         ".positionalArity 2 1", [], []),
    ]
    for setup, call, supply, expected, error, expected_calls, bindings in controls:
        source = (setup + "prior = object()\ndef exercise():\n    a = object()\n    " + call +
                  "\nexercise()\ntail = 9\n")
        for helpers, placement in placements if supply else (({}, False),):
            state, namespace, calls = execute(source, helpers, placement)
            assert state == expected and calls == expected_calls
            assert type(namespace["prior"]) is object and namespace.get("tail") == (9 if expected is None else None)
            if setup.startswith("saved"):
                assert namespace["saved"] is helpers["___assertEqual"] and namespace["___assertEqual"] == 7
        ordinary = ".normal" if error is None else f".raised ({error})"
        if error is None:
            seeded = ".ok .none"
        elif expected[0] == "assert":
            seeded = ".error (.raised (.assertionError (.integerPair 4 5)))"
        else:
            seeded = f".error (.raised (.runtime ({error})))"
        bindings = ", ".join(['("prior", .stockObject ⟨1⟩)', *bindings])
        yield source, f"#guard linkedEquality pythonSource {str(supply).lower()} ({ordinary}) ({seeded}) [{bindings}]"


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
    print(json.dumps({"cpython": "3.13.5", "controls": len(fixtures) - 1, "pin_prefix": 4}))

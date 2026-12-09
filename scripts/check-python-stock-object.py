# SPDX-License-Identifier: MIT
"""Check stock object construction and reached __class__ operands against CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


PRIOR = runpy.run_path(str(Path(__file__).with_name("check-python-closure-positional-discard.py")))
SUITE = PRIOR["SUITE"]
INTAKE = PRIOR["INTAKE"]
IMPORTS = PRIOR["CALL"]["IMPORTS"]
LEAN = """
open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions.Run
open Core.Module.SeededCall

private def startingHeap : Core.Closure.Heap :=
  ⟨1, fun address => if address == 0 then some (.int 37) else none, [], []⟩

private def withStock (space : Namespace) (supply : Bool) : Namespace :=
  if supply then Seeded.stockObjectSeed space else space

private def reachedHeap (heap : Core.Closure.Heap) (objects : Nat) : Bool :=
  heap.next == objects + 1 && (heap.contents 0).map Seeded.seededValue == some (.int 37) &&
    (List.range objects).all fun index => heap.hasStockObject ⟨index + 1⟩

private def stockRun (source : Source.Module) (supply : Bool) (outcome : Completion)
    (seededOutcome : Except Seeded.ModuleFailure Unit) (objects : Nat)
    (bindings : Bindings) (calls : List (String × Result)) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let initial := Seeded.callbackSession (withStock .empty supply) startingHeap
  let (_, state) := runPrefix compiled.table 256 (.ready initial compiled.instructions)
  let .finished session result := state | return false
  let checkProfile (space : Namespace) : Bool :=
    let result := Seeded.run space compiled startingHeap
    result.completion == seededOutcome && reachedHeap result.heap objects &&
      result.residual.builtins == space.builtins && result.lists == .empty &&
      bindings.all (fun (name, value) => result.residual.lookupGlobal name == some value) &&
      result.calls.all (·.observation.caught.isNone) &&
      result.calls.map (fun call => (call.callee, call.observation.result)) == calls
  return result == outcome && reachedHeap session.heap objects && session.lists == .empty &&
    bindings.all (fun (name, value) => (session.globals name).map Seeded.seededValue == some value) &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all
      (fun space => checkProfile (withStock space supply)) &&
    (!supply || checkProfile ((Seeded.legacySeed .preamble).bindGlobal "object" .stockObjectClass))
private def pinWithStock (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let initial := Seeded.callbackSession (withStock .empty true) startingHeap
  let (_, ordinary) := runPrefix compiled.table 256 (.ready initial compiled.instructions)
  let .finished session (.raised (.nameError "___assertEqual")) := ordinary | return false
  let supplied (placement : Seeded.SeedPlacement) := Id.run do
    let space := Seeded.stockObjectSeed (Seeded.legacySeed placement)
    let reached := Seeded.run space compiled startingHeap
    let initial := Seeded.callbackSession space startingHeap
    let (_, state) := runPrefix compiled.table 256 (.ready initial compiled.instructions)
    let .finished ordinary .normal := state | return false
    return reached.completion.isOk && reachedHeap reached.heap 1 && reachedHeap ordinary.heap 1 &&
      reached.residual.builtins == space.builtins &&
      reached.calls.map (fun call => (call.callee, call.observation.result)) ==
        [("test_object_class", .ok .none)]
  return reachedHeap session.heap 1 && supplied .builtin && supplied .preamble

"""

POSITIVE = """saved = object
a = object()
alias = a
b = object()
a = b
object = 7
c = saved()
def check(cls, expected):
    assert expected == 5
    instance = cls()
    return instance
def exercise():
    local = alias
    check(local.__class__, 5)
    check(b.__class__, 5)
exercise()
tail = 9
"""


def controls():
    for preamble in (False, True):
        counts = []

        def trace(frame, event, _):
            if frame.f_code.co_filename == "<stock object>" and frame.f_code.co_name == "check" and event == "return":
                assert frame.f_locals["cls"] is object
                counts.append(frame.f_locals["instance"])
            return trace

        values = ({"object": object, "__builtins__": {}} if preamble
                  else {"__builtins__": {"object": object}})
        saved_trace = sys.gettrace()
        sys.settrace(trace)
        try:
            exec(compile(POSITIVE, "<stock object>", "exec", dont_inherit=True, optimize=0), values)
        finally:
            sys.settrace(saved_trace)
        assert values["saved"] is object and values["object"] == 7 and values["tail"] == 9
        assert values["a"] is values["b"] and len(counts) == 2
        instances = [values["alias"], values["b"], values["c"], *counts]
        assert all(type(instance) is object for instance in instances)
        assert len({id(instance) for instance in instances}) == 5
    yield POSITIVE, """#guard stockRun pythonSource true .normal (.ok ()) 5
  [("saved", .stockObjectClass), ("a", .stockObject ⟨2⟩), ("alias", .stockObject ⟨1⟩),
   ("b", .stockObject ⟨2⟩), ("c", .stockObject ⟨3⟩), ("object", .int 7), ("tail", .int 9)]
  [("object", .ok (.stockObject ⟨1⟩)), ("object", .ok (.stockObject ⟨2⟩)),
   ("saved", .ok (.stockObject ⟨3⟩)), ("exercise", .ok .none)]"""

    cases = [
        ("result = object(missing)\n", False, ("missing", "object"), '.nameError "object"', 0, [],
         "object", []),
        ("object = 0\nresult = object(missing)\n", True, ("missing", "missing"), '.nameError "missing"', 0,
         ['("object", .int 0)'], "object", []),
        ("object = 0\nresult = object()\n", True, ("type", "'int' object is not callable"), ".notCallable", 0,
         ['("object", .int 0)'], "object", []),
        ("result = object(7)\n", True, ("type", "object() takes no arguments"), ".positionalArity 0 1", 0, [],
         "object", []),
        ("""a = object()
def exercise():
    absent(receiver.__class__, later)
exercise()
""", True, ("missing", "absent"), '.nameError "absent"', 1, ['("a", .stockObject ⟨1⟩)'], "exercise",
         ['("object", .ok (.stockObject ⟨1⟩))']),
        ("""a = object()
def use(x, y):
    pass
def exercise():
    use(receiver.__class__, later)
exercise()
""", True, ("missing", "receiver"), '.nameError "receiver"', 1, ['("a", .stockObject ⟨1⟩)'], "exercise",
         ['("object", .ok (.stockObject ⟨1⟩))']),
        ("""a = object()
def use(x, y):
    pass
def exercise():
    use(a.__class__, later)
exercise()
""", True, ("missing", "later"), '.nameError "later"', 1, ['("a", .stockObject ⟨1⟩)'], "exercise",
         ['("object", .ok (.stockObject ⟨1⟩))']),
        ("""def exercise():
    a = object()
    a()
exercise()
""", True, ("type", "'object' object is not callable"), ".notCallable", 1, [], "exercise", []),
    ]
    for source, supply, expected, error, objects, bindings, last, receipts in cases:
        status, namespace, _ = PRIOR["cpython"](source, seed={"object": object} if supply else {})
        assert status == expected and "result" not in namespace
        failure = f".error (.raised (.runtime ({error})))"
        receipts = ", ".join([*receipts, f'("{last}", {failure})'])
        yield source, f"""#guard stockRun pythonSource {str(supply).lower()} (.raised ({error}))
  ({failure}) {objects} [{", ".join(bindings)}] [{receipts}]"""

    source = """def use(cls):
    pass
def exercise():
    global a
    use(a.__class__)
a = object()
original = a
a = 7
exercise()
"""
    completion, namespace, _ = PRIOR["cpython"](source, seed={"object": object})
    assert completion is None and namespace["a"] == 7 and type(namespace["original"]) is object
    yield source, """#guard stockRun pythonSource true (.executorFault .unsupportedStockClassReceiver)
  (.error (.directCallFault .unsupportedStockClassReceiver)) 1
  [("a", .int 7), ("original", .stockObject ⟨1⟩)] [("object", .ok (.stockObject ⟨1⟩))]"""


def pin_cases(upstream):
    path = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
    source = SUITE["pinned_source"](upstream, path,
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:4]) + "\ntest_object_class()\n"
    builtin, preamble = PRIOR["pinned_helpers"](upstream)
    for bindings, global_seed in (({}, False), (builtin, False), (preamble, True)):
        status, _, _ = PRIOR["cpython"](source, seed=bindings, preamble=global_seed)
        assert status == ("missing", "object")
        status, _, _ = PRIOR["cpython"](prefix, seed={"object": object, **bindings}, preamble=global_seed)
        assert status == (None if bindings else ("missing", "___assertEqual"))

    yield "".join(lines[:4]), "#guard (compile pythonSource).isOk"
    yield "".join(lines[:5]), "#guard (compile pythonSource).isOk"
    yield source, """#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""
    yield prefix, """#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]
#guard pinWithStock pythonSource"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == SUITE["UPSTREAM_REVISION"]
    reached = list(controls())
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        INTAKE["check_lean_batch"](fixture, fixture.with_suffix(".lean"), reached + list(pin_cases(args.upstream)),
                                   LEAN, extra_imports=IMPORTS)
    print(json.dumps({"cpython": "3.13.5", "controls": len(reached), "pin_prefix": 4}))

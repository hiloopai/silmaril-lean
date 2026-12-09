# SPDX-License-Identifier: MIT
"""Compare checked exact list and tuple reads with CPython 3.13.5."""

import argparse
import builtins
from dataclasses import dataclass
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


SUPPORT = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-callback.py")))
STOCK = SUPPORT["STOCK"]
PINS = {
    "testlists3.py": "3448d782bd9f74e5453af92fd34bf05394b1210f98f3c1ff91b10e87a777ba95",
    "testlists4.py": "9b8180f98c083fb6df7527dc87a60206486dd395385a349fcc521d4a3391be55",
    "testtuples10.py": "3d42b57379c09ec9722bb45569252ae8fb774b23915852a6b83bc09f9b98fb19",
}

LEAN = SUPPORT["LEAN"] + """
private def indexSpace (placement : Seeded.SeedPlacement) : Namespace :=
  let bindings : Bindings := [("IndexError", .exceptionClass .indexError), ("TypeError", .exceptionClass .typeError)]
  match placement with
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def indexError (message : String) : RuntimeError :=
  .raisedInstance (.message .indexError (Core.Text.ofString message))

private def flatListCell (address : Nat) (values : List Int) : Value :=
  .flatList ⟨address, values.map .int⟩

private def projectInvocation (table : Core.Closure.Executor.CodeTable) (rows : CodeRows)
    (invocation : Core.Module.Functions.Invocation) : Option Core.Module.Functions.Invocation := do
  let .running heap frame body stack := invocation.state | none
  let (ordinaryEvents, ordinary) := invocation.runPrefix table 128
  let (finiteEvents, finite) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
    invocation.classBuilder 128 (.running ⟨tableOf heap, frame⟩ body stack)
  guard (ordinaryEvents.map eventView == finiteEvents.map eventView)
  let matched : Bool := match ordinary.state, finite with
    | .finished reached result, .finished projected other =>
      reprStr result == reprStr other && heapView reached == heapView projected.project
    | .faulted reached _ fault, .faulted projected _ other =>
      fault == other && heapView reached == heapView projected.project
    | _, _ => false
  guard matched
  return ordinary

private def countProjected {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (rows : CodeRows) : Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .calling invocation rest => do
    let reached ← projectInvocation table rows invocation
    (countProjected table rows fuel (advance table (.calling reached rest)).2).map (· + 1)
  | fuel + 1, .trying (.calling invocation steps phase fresh) rest => do
    let reached ← projectInvocation table rows invocation
    (countProjected table rows fuel (advance table (.trying (.calling reached steps phase fresh) rest)).2).map (· + 1)
  | fuel + 1, state => countProjected table rows fuel (advance table state).2

private def verifyIndex (source : Source.Module) (error : Option RuntimeError) (invocations : Nat)
    (cells : List Value) (expected : Bindings := []) (absent : List String := [])
    (exactHeap := true) (supplied : Seeded.SeedPlacement → Namespace := indexSpace) (calls := 0) :
    Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let space := supplied placement
    let initial := State.ready (Seeded.callbackSession space .empty) compiled.instructions
    let (_, .finished reached completion) := runPrefix compiled.table 512 initial | return false
    let seeded := Seeded.run space compiled
    let expectedCompletion := error.elim (.ok ()) (fun cause => .error (.ofCall (Seeded.callbackError space cause)))
    let ordinaryCompletion := match error with
      | some .assertionError => Completion.assertionError
      | other => other.elim .normal .raised
    return completion == ordinaryCompletion && seeded.completion == expectedCompletion &&
      countProjected compiled.table rows 512 initial == some invocations &&
      heapView reached.heap == heapView seeded.heap &&
      (!exactHeap || heapView reached.heap == cells.map some) &&
      seeded.residual.builtins == space.builtins && seeded.calls.length == calls &&
      expected.all (fun (name, value) => (reached.globals name).map Seeded.seededValue == some value &&
        seeded.residual.lookupGlobal name == some value) &&
      absent.all (fun name => (reached.globals name).isNone && (seeded.residual.lookupGlobal name).isNone)

private def fixedMiss (source : Source.Module) (cells : List Value) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let initial := State.ready (seed .empty) compiled.instructions
  let (_, .finished reached (.raised (.nameError "IndexError"))) := runPrefix compiled.table 512 initial | return false
  return heapView reached.heap == cells.map some &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all fun space =>
      let seeded := Seeded.run space compiled
      seeded.completion == .error (.raised (.runtime (.nameError "IndexError"))) &&
      heapView seeded.heap == heapView reached.heap
"""


@dataclass(frozen=True)
class Case:
    label: str
    source: str
    lean: str
    bindings: dict
    error: tuple | None = None
    absent: tuple = ()


def cases(pins):
    for filename, value in (("testlists3.py", 5), ("testlists4.py", 6), ("testtuples10.py", 11)):
        count, cells = (2, "[]") if filename == "testtuples10.py" else (1, "[flatListCell 0 [5, 6]]")
        yield Case(filename, pins[filename], f"""
#guard verifyIndex pythonSource none {count} {cells} [("x", .int {value})]
#guard fixedMiss pythonSource {cells}
""", {"x": value})
    yield Case("live tuple and list display reads", """\
flag = True
item = [4, 5][flag]
t = (10, "text")
part = t[-1]
base = [4, 5][False]
""", """
#guard verifyIndex pythonSource none 3 []
  [("item", .int 5), ("part", .text (Core.Text.ofString "text")), ("base", .int 4)] [] false
""", {"item": 5, "part": "text", "base": 4})
    yield Case("handler target cleanup and reached list", """\
caught = 17
try:
    [5, 6][2]
except IndexError as caught:
    observed = 1
""", """
#guard verifyIndex pythonSource none 1 [flatListCell 0 [5, 6]] [("observed", .int 1)] ["caught"]
""", {"observed": 1}, absent=("caught",))
    yield Case("reraising retains the index error and deletes target", """\
try:
    [5, 6][2]
except IndexError as caught:
    observed = 1
    raise
""", """
#guard verifyIndex pythonSource (some (indexError "list index out of range")) 1
  [flatListCell 0 [5, 6]] [("observed", .int 1)] ["caught"]
""", {"observed": 1}, (IndexError, "list index out of range"), ("caught",))
    yield Case("wrong handler propagates tuple error", """\
try:
    (5, 6)[-3]
except TypeError:
    late = 1
""", """
#guard verifyIndex pythonSource (some (indexError "tuple index out of range")) 1 [] [] ["late"]
""", {}, (IndexError, "tuple index out of range"), ("late",))
    yield Case("index lookup failure keeps evaluated list", """\
result = [10][missing]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [flatListCell 0 [10]] [] ["result", "late"]
""", {}, (NameError, "name 'missing' is not defined"), ("result", "late"))
    yield Case("failed receiver element skips index lookup", """\
result = [first][second]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "first")) 1 [] [] ["result", "late"]
""", {}, (NameError, "name 'first' is not defined"), ("result", "late"))
    yield Case("noninteger stock key", """\
key = "bad"
result = [10][key]
late = 1
""", """
private def failure := Core.Closure.Class.typeError "list indices must be integers or slices, not str"
#guard verifyIndex pythonSource (some failure) 1 [flatListCell 0 [10]] [] ["result", "late"]
""", {}, (TypeError, "list indices must be integers or slices, not str"), ("result", "late"))
    yield Case("oversized stock key", """\
result = (10,)[9223372036854775808]
late = 1
""", """
#guard verifyIndex pythonSource (some (indexError "cannot fit 'int' into an index-sized integer"))
  1 [] [] ["result", "late"]
""", {}, (IndexError, "cannot fit 'int' into an index-sized integer"), ("result", "late"))


def audit(case):
    for placement in ("builtin", "preamble"):
        helpers = {"IndexError": IndexError, "TypeError": TypeError}
        stock = {name: value for name, value in vars(builtins).items() if name not in helpers}
        namespace = {"__builtins__": stock}
        (stock if placement == "builtin" else namespace).update(helpers)
        observed = None
        try:
            exec(compile(case.source, case.label, "exec"), namespace)
        except Exception as error:
            observed = type(error), str(error)
        assert observed == case.error, (case.label, placement, observed, case.error)
        for name, expected in case.bindings.items():
            value = namespace[name]
            assert type(value) is type(expected) and value == expected, (case.label, name, value)
        assert all(name not in namespace for name in case.absent), (case.label, namespace.keys())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    assert sys.maxsize == (1 << 63) - 1
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pins = {name: STOCK["SUITE"]["pinned_source"](
        args.upstream, f"tests/python/programs/original/k-python/programs/{name}", digest)
        for name, digest in PINS.items()}
    suite = list(cases(pins))
    for case in suite:
        audit(case)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            fixture, fixture.with_suffix(".lean"), [(case.source, case.lean) for case in suite], LEAN,
            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS,
                      "placements": ["builtin", "preamble"], "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

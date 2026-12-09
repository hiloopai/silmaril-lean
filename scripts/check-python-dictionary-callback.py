# SPDX-License-Identifier: MIT
"""Replay an exact stock dictionary callback under the pinned exception helper."""

import argparse
import ast
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
LINKED = runpy.run_path(str(HERE / "check-python-linked-class-results.py"))
STOCK = LINKED["STOCK"]
PIN = "tests/python/programs/original/lambda-py/python-reference/dict/dict-clear.py"
PIN_SHA = "125aeabb914c920e323fb603bc43abedbf218ae8f991e9e8848d8e075e84f499"
HELPERS = "tests/python/evaluation/programs.py"
HELPERS_SHA = "55091465bd9ff2b6f784d31b48798f50dfffb98b712e22c96fe4092b6e4eb37f"
DIAGNOSTIC = "did not raise exception"
ARITY = "dict.clear() takes no arguments (1 given)"

LEAN = LINKED["LEAN"] + """
open Core.Closure (RuntimeError)
open Core.Module.SeededCall (Raised)

private def boundSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let bindings : Bindings := [("___assertEqual", .helper .assertEqual),
    ("___assertRaises", .helper (.assertRaises (.text "did not raise exception"))),
    ("TypeError", .exceptionClass .typeError), ("ValueError", .exceptionClass .valueError),
    ("Exception", .exceptionClass .exception)]
  match placement with
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def arityError : RuntimeError :=
  Core.Closure.Class.typeError "dict.clear() takes no arguments (1 given)"

private def noRaise : RuntimeError :=
  Core.Closure.assertFailError (Core.Text.ofString "did not raise exception")

private def observed {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (rows : CodeRows) : Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .calling invocation rest => do
    let .running heap frame body stack := invocation.state | none
    let (events, reached) := invocation.runPrefix table 512
    let (otherEvents, finite) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
      invocation.classBuilder 512 (.running ⟨tableOf heap, frame⟩ body stack)
    let matched := match reached.state, finite with
      | .finished core result, .finished other outcome =>
        reprStr result == reprStr outcome && heapView core == heapView other.project
      | .faulted core _ fault, .faulted other _ different =>
        fault == different && heapView core == heapView other.project
      | _, _ => false
    if matched && events.map eventView == otherEvents.map eventView then
      (observed table rows fuel (advance table (.calling reached rest)).2).map (· + 1)
    else none
  | fuel + 1, state => observed table rows fuel (advance table state).2

private def verifyCells (source : Source.Module) (ordinary : Completion)
    (completion : Except Seeded.ModuleFailure Unit) (invocations : Nat)
    (cells : List (Option Value)) (bindings : Bindings)
    (calls : List (String × Result × Option Raised)) (absent : List String := [])
    (supplied : Seeded.SeedPlacement → Namespace := boundSeed) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let space := supplied placement
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let (_, final) := runPrefix compiled.table 512 initial
    let .finished residual outcome := final | return false
    let seeded := Seeded.run space compiled startingHeap
      return outcome == ordinary && observed compiled.table rows 512 initial == some invocations &&
      seeded.completion == completion && heapView residual.heap == cells && heapView seeded.heap == cells &&
      seeded.residual.builtins == space.builtins &&
      bindings.all (fun (name, value) => (residual.globals name).map Seeded.seededValue == some value &&
        seeded.residual.lookupGlobal name == some value) &&
      absent.all (fun name => (residual.globals name).isNone &&
        (seeded.residual.lookupGlobal name).isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result, call.observation.caught)) == calls

private def verifyBound (source : Source.Module) (ordinary : Completion)
    (completion : Except Seeded.ModuleFailure Unit) (invocations : Nat)
    (objects : List (List Core.Module.Dictionary.Entry)) (bindings : Bindings)
    (calls : List (String × Result × Option Raised)) (absent : List String := [])
    (supplied : Seeded.SeedPlacement → Namespace := boundSeed) : Bool :=
  verifyCells source ordinary completion invocations
    (some (.int 37 : Value) :: objects.map (some ∘ Value.dictionaryData)) bindings calls absent supplied

private def fixedBound (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (_, result) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished residual (.raised (.nameError "___assertEqual")) := result | return false
  let empty := Seeded.run Namespace.empty compiled
  return residual.heap.dictionaryEntries? ⟨0⟩ == some [] && residual.heap.next == 1 &&
    empty.completion == .error (.raised (.runtime (.nameError "___assertEqual"))) &&
    empty.heap.next == 1 &&
    [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
      let reached := Seeded.run (Seeded.legacySeed placement) compiled
      reached.completion == .error (.raised (.runtime (.nameError "TypeError"))) &&
        heapView reached.heap == [some (.dictionaryData []), some (.dictionaryData [])] &&
        reached.calls.map (·.callee) == ["d.clear", "___assertEqual"]

open Core.Closure in
#guard match Executor.readValueAttribute startingHeap (.dictionary ⟨0⟩) "clear" with
  | .error .unsupportedDictionaryOperand => true
  | _ => false
"""


def helpers(upstream, names=("___assertEqual", "___assertRaises")):
    path = upstream / HELPERS
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HELPERS_SHA
    syntax = ast.parse(raw)
    preamble, = [ast.literal_eval(node.value) for node in syntax.body
                 if isinstance(node, ast.Assign) and any(
                     isinstance(target, ast.Name) and target.id == "LAMBDA_PY_PREAMBLE"
                     for target in node.targets)]
    chosen = [node for node in ast.parse(preamble).body if isinstance(node, ast.FunctionDef) and node.name in names]
    assert {function.name for function in chosen} == set(names)
    scope = {"__builtins__": {}}
    exec(compile(ast.Module(chosen, []), str(path), "exec", dont_inherit=True, optimize=0), scope)
    return {name: scope[name] for name in names}


def execute(source, definitions, preamble, methods=("clear",), **classes):
    supplied = dict(definitions, TypeError=TypeError, ValueError=ValueError, Exception=Exception, **classes)
    scope = {"__builtins__": {}}
    (scope if preamble else scope["__builtins__"]).update(supplied)
    filename = "<dictionary callback>"
    calls, failures = [], []
    helper_code = definitions["___assertRaises"].__code__

    def profile(frame, event, callee):
        if frame.f_code.co_filename != filename and frame.f_code is not helper_code:
            return
        if (event in ("c_return", "c_exception") and getattr(callee, "__name__", None) in methods
                and type(getattr(callee, "__self__", None)) is dict):
            calls.append((event, callee.__self__))

    def trace(frame, event, arg):
        if frame.f_code is helper_code and event == "exception":
            failures.append(arg[1])
        return trace

    old_trace, old_profile = sys.gettrace(), sys.getprofile()
    try:
        sys.settrace(trace)
        sys.setprofile(profile)
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), scope)
    except Exception as error:
        result = error
    else:
        result = None
    finally:
        sys.settrace(old_trace)
        sys.setprofile(old_profile)
    return result, scope, calls, failures


@dataclass(frozen=True)
class Case:
    label: str
    source: str
    check: str


def cases(raw):
    yield Case("unchanged pin", raw, """
#guard verifyBound pythonSource .normal (.ok ()) 2 [[], []] [("d", .dictionary ⟨1⟩)]
  [("d.clear", .ok .none, none), ("___assertEqual", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime arityError))]
#guard fixedBound pythonSource
""")
    yield Case("caught arity after rebinding", """d = {1: 2}
alias = d
saved = d.clear
d = {3: 4}
check = ___assertRaises
___assertRaises = 0
check(Exception, saved, 17)
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1
  [[(.scalar (.int 1), .scalar (.int 2))], [(.scalar (.int 3), .scalar (.int 4))]]
  [("alias", .dictionary ⟨1⟩), ("d", .dictionary ⟨2⟩), ("saved", .boundDictionary .clear ⟨1⟩)]
  [("check", .ok .none, some (.runtime arityError))]
""")
    yield Case("unexpected exception", """d = {1: 2}
alias = d
___assertRaises(ValueError, d.clear, None)
late = 9
""", """
#guard verifyBound pythonSource (.raised arityError) (.error (.raised (.runtime arityError))) 1
  [[(.scalar (.int 1), .scalar (.int 2))]] [("d", .dictionary ⟨1⟩), ("alias", .dictionary ⟨1⟩)]
  [("___assertRaises", .error (.raised (.runtime arityError)), none)] ["late"]
""")
    yield Case("normal callback mutates earlier receiver", """d = {1: 2}
alias = d
saved = d.clear
d = {3: 4}
___assertRaises(TypeError, saved)
late = 9
""", """
#guard verifyBound pythonSource (.raised noRaise) (.error (.raised (.assertionError (.text "did not raise exception")))) 1
  [[], [(.scalar (.int 3), .scalar (.int 4))]]
  [("d", .dictionary ⟨2⟩), ("alias", .dictionary ⟨1⟩), ("saved", .boundDictionary .clear ⟨1⟩)]
  [("___assertRaises", .error (.raised (.assertionError (.text "did not raise exception"))), none)] ["late"]
""")
    yield Case("ordered later argument failure", """d = {1: 2}
other = {3: 4}
___assertRaises(TypeError, d.clear, other.clear(), missing)
late = 9
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing")) (.error (.raised (.runtime (.nameError "missing")))) 1
  [[(.scalar (.int 1), .scalar (.int 2))], []]
  [("d", .dictionary ⟨1⟩), ("other", .dictionary ⟨2⟩)] [("other.clear", .ok .none, none)] ["late"]
""")
    yield Case("callee lookup precedes receiver and arguments", """d = {1: 2}
missing_helper(TypeError, missing_receiver.clear, d.clear())
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing_helper"))
  (.error (.raised (.runtime (.nameError "missing_helper")))) 1
  [[(.scalar (.int 1), .scalar (.int 2))]] [("d", .dictionary ⟨1⟩)] []
""")
    yield Case("receiver lookup precedes later argument effects", """d = {1: 2}
___assertRaises(TypeError, missing_receiver.clear, d.clear())
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing_receiver"))
  (.error (.raised (.runtime (.nameError "missing_receiver")))) 1
  [[(.scalar (.int 1), .scalar (.int 2))]] [("d", .dictionary ⟨1⟩)] []
""")
    yield Case("unadmitted callable", """def callback(value):
    pass
d = {1: 2}
___assertRaises(TypeError, callback, 17)
late = 9
""", """
#guard verifyBound pythonSource (.executorFault .unsupportedPreparedCall) (.error .unsupported) 1
  [[(.scalar (.int 1), .scalar (.int 2))]] [("d", .dictionary ⟨1⟩)]
  [("___assertRaises", .error .unsupported, none)] ["late"]
""")


def audit(case, definitions):
    for placement in (False, True):
        result, scope, calls, failures = execute(case.source, definitions, placement)
        match case.label:
            case "unchanged pin":
                assert result is None and scope["d"] == {}
                assert [kind for kind, _ in calls] == ["c_return", "c_exception"]
                assert all(receiver is scope["d"] for _, receiver in calls)
                assert len(failures) == 1 and type(failures[0]) is TypeError and failures[0].args == (ARITY,)
            case "caught arity after rebinding":
                assert result is None and scope["d"] == {3: 4} and scope["alias"] == {1: 2}
                assert scope["saved"].__self__ is scope["alias"]
                assert calls == [("c_exception", scope["alias"])] and failures[0].args == (ARITY,)
            case "unexpected exception":
                assert type(result) is TypeError and result is failures[0] and result.args == (ARITY,)
                assert scope["alias"] is scope["d"] and scope["d"] == {1: 2} and "late" not in scope
            case "normal callback mutates earlier receiver":
                assert type(result) is AssertionError and result.args == (DIAGNOSTIC,)
                assert scope["alias"] == {} and scope["d"] == {3: 4} and "late" not in scope
                assert len(calls) == 1 and calls[0][0] == "c_return" and calls[0][1] is scope["alias"]
            case "ordered later argument failure":
                assert type(result) is NameError and result.name == "missing"
                assert scope["d"] == {1: 2} and scope["other"] == {} and "late" not in scope
                assert calls == [("c_return", scope["other"])] and not failures
            case "callee lookup precedes receiver and arguments" | "receiver lookup precedes later argument effects":
                name = "missing_helper" if case.label.startswith("callee") else "missing_receiver"
                assert type(result) is NameError and result.name == name
                assert scope["d"] == {1: 2} and not calls and not failures
            case "unadmitted callable":
                assert type(result) is AssertionError and result.args == (DIAGNOSTIC,)
                assert scope["d"] == {1: 2} and not calls and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    raw = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, PIN_SHA)
    suite = list(cases(raw))
    definitions = helpers(args.upstream)
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                            [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pin": PIN, "sha256": PIN_SHA,
                      "helper_source_sha256": HELPERS_SHA, "placements": ["builtin", "preamble"],
                      "checks": [case.label for case in suite], "whole_pin": "normal"}))


if __name__ == "__main__":
    main()

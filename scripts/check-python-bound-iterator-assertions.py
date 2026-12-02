# SPDX-License-Identifier: MIT
"""Compare bound iterator calls and checked exception context with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from textwrap import dedent
from types import MethodWrapperType, WrapperDescriptorType


ITERATOR = runpy.run_path(str(Path(__file__).with_name("check-python-stock-tuple-iterator.py")))
STOCK = ITERATOR["STOCK"]
PIN = "tests/python/programs/original/k-python/programs/testtuples5.py"
SHA = "7c7170196d28c2a8073e548ea0e69a69e40c1c9283e202ab34bee9bbdcdd91e6"

LEAN = ITERATOR["LEAN"] + """
private def boundPinSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let bindings : Bindings := [
    ("iter", .builtin (.iterator .iter)), ("StopIteration", .exceptionClass .stopIteration)]
  match placement with
  | .builtin => { builtins := bindings, moduleGlobals := [] }
  | .preamble => { builtins := [], moduleGlobals := bindings }

private def boundPinCheck (source : Source.Module) : Bool :=
  verifyIteratorIn boundPinSeed source .normal
    [("iter", .ok (.tupleIterator ⟨1⟩)), ("x.__next__", .ok (.int 5)),
     ("x.__next__", .ok (.int 6)), ("x.__next__", thrown stop)] 4
    [.tupleIteratorData [], .exceptionInstance (.unchainedStopIteration ⟨2⟩)]
    [("x", .tupleIterator ⟨1⟩), ("y", .int 6), ("z", .int 7)] ["e"]

private def contextSpace (placement : Seeded.SeedPlacement) : Namespace :=
  let space := boundPinSeed placement
  match placement with
  | .builtin => { space with builtins := ("RuntimeError", .exceptionClass .runtimeError) :: space.builtins }
  | .preamble => space.bindGlobal "RuntimeError" (.exceptionClass .runtimeError)

private def witnessed : Core.Closure.ExceptionInstance := .unchainedStopIteration ⟨2⟩

open Core.Closure in
#guard match Executor.readValueAttribute startingHeap (.exceptionInstance (.empty .stopIteration)) "__context__" with
  | .error .unsupportedExceptionContext => true
  | _ => false

open Core.Closure in
#guard match Executor.readValueAttribute startingHeap (.exceptionInstance (.unchainedStopIteration ⟨0⟩)) "__context__" with
  | .error .unsupportedExceptionContext => true
  | _ => false

private def untrackedRejected (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let space := contextSpace placement
    let (_, ordinary) := runPrefix compiled.table 512 (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished reached (.executorFault .unsupportedExceptionContext) := ordinary | return false
    let seeded := Seeded.run space compiled startingHeap
    return seeded.completion == .error .unsupported && reached.heap.next == startingHeap.next &&
      seeded.heap.next == startingHeap.next && (reached.globals "e").isNone &&
      (seeded.residual.lookupGlobal "e").isNone &&
      (reached.globals "saved").map Seeded.seededValue == some (.exceptionInstance (.empty .stopIteration)) &&
      seeded.residual.lookupGlobal "saved" == some (.exceptionInstance (.empty .stopIteration))

private def fixedBoundPin (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished ordinary (.raised (.nameError "StopIteration")) := state | return false
  return ordinary.heap.next == 0 && (ordinary.globals "x").isNone &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all fun space =>
      let result := Seeded.run space compiled
      result.completion == .error (.raised (.runtime (.nameError "StopIteration"))) &&
        result.heap.next == 0 && (result.residual.lookupGlobal "x").isNone

open Core.Closure in
#guard match Iterator.bindNext startingHeap (.tupleIterator ⟨0⟩) with
  | .error .unsupportedPreparedCall => true
  | _ => false
"""


def execute(source, preamble, *, pin=False, exception_object=False):
    supplied = {"iter": iter, "StopIteration": StopIteration}
    if not pin:
        supplied.update(next=next, AssertionError=AssertionError, RuntimeError=RuntimeError)
    env = {"__builtins__": {}}
    (env if preamble else env["__builtins__"]).update(supplied)
    filename = "<bound iterator assertions>"
    calls, errors, contexts = [], [], []

    def call(code, offset, callee, first_argument):
        if code.co_filename == filename:
            if callee is iter:
                calls.append("iter")
            elif callee is next:
                calls.append("next")
            elif isinstance(callee, (MethodWrapperType, WrapperDescriptorType)) and callee.__name__ == "__next__":
                calls.append("__next__")

    def trace(frame, event, arg):
        if frame.f_code.co_filename == filename:
            if event == "exception":
                errors.append((frame.f_lineno, arg[0], arg[1].args))
            if event == "line" and "e" in frame.f_globals:
                contexts.append((frame.f_lineno, frame.f_globals["e"].__context__))
        return trace

    sys.monitoring.use_tool_id(4, "bound iterator assertions")
    sys.monitoring.register_callback(4, sys.monitoring.events.CALL, call)
    sys.monitoring.set_events(4, sys.monitoring.events.CALL)
    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), env)
    except Exception as caught:
        outcome = caught if exception_object else (type(caught), caught.args)
    else:
        outcome = None
    finally:
        sys.settrace(previous)
        sys.monitoring.set_events(4, 0)
        sys.monitoring.register_callback(4, sys.monitoring.events.CALL, None)
        sys.monitoring.free_tool_id(4)
    return outcome, env, calls, errors, contexts


def pin_cases(upstream):
    raw = STOCK["SUITE"]["pinned_source"](upstream, PIN, SHA)
    lines = raw.splitlines(keepends=True)
    prefix = "".join(lines[:9])
    derivative = prefix + "".join(lines[10:])
    for source in (raw, prefix, derivative):
        for preamble in (False, True):
            outcome, scope, calls, errors, contexts = execute(source, preamble, pin=True)
            assert outcome is None and "e" not in scope and (scope["y"], scope["z"]) == (6, 7)
            assert calls == ["iter", "__next__", "__next__", "__next__"]
            assert errors == [(6, StopIteration, ())] and list(scope["x"]) == []
            if source == raw:
                assert (10, None) in contexts
    yield raw, "#guard boundPinCheck pythonSource\n#guard fixedBoundPin pythonSource"
    yield prefix, "#guard boundPinCheck pythonSource\n#guard fixedBoundPin pythonSource"
    yield derivative, "#guard boundPinCheck pythonSource"


def context_controls():
    reraise = dedent("""
        x = iter((5,))
        try:
            assert x.__next__() == 5
            assert x.__next__() and False
        except StopIteration as e:
            saved = e
            assert saved.__context__ is None
            raise
        finally:
            cleaned = 1
        """)
    for preamble in (False, True):
        raised, scope, calls, _, _ = execute(reraise, preamble, exception_object=True)
        assert type(raised) is StopIteration and raised is scope["saved"] and raised.__context__ is None
        assert "e" not in scope and scope["cleaned"] == 1 and list(scope["x"]) == []
        assert calls == ["iter", "__next__", "__next__"]
    yield reraise, """
#guard verifyIteratorIn contextSpace pythonSource (.raised (.raisedInstance witnessed))
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("x.__next__", .ok (.int 5)), ("x.__next__", thrown stop)] 3
  [.tupleIteratorData [], .exceptionInstance witnessed]
  [("saved", .exceptionInstance witnessed), ("cleaned", .int 1)] ["e"]
"""

    inactive = dedent("""
        try:
            raise
        except RuntimeError as e:
            saved = e
        """)
    for preamble in (False, True):
        raised, scope, calls, _, _ = execute(inactive, preamble, exception_object=True)
        assert raised is None and calls == [] and "e" not in scope
        assert type(scope["saved"]) is RuntimeError and str(scope["saved"]) == "No active exception to reraise"
        assert scope["saved"].__context__ is None
    yield inactive, """
#guard verifyIteratorIn contextSpace pythonSource .normal [] 0 []
  [("saved", .exceptionInstance (.message .runtimeError (Core.Text.ofString "No active exception to reraise")))] ["e"]
"""

    untracked = dedent("""
        try:
            raise StopIteration()
        except StopIteration as e:
            saved = e
            assert e.__context__ is None
        """)
    for preamble in (False, True):
        raised, scope, _, _, _ = execute(untracked, preamble, exception_object=True)
        assert raised is None and scope["saved"].__context__ is None and "e" not in scope
    yield untracked, "#guard untrackedRejected pythonSource"

    nested = dedent("""
        x = iter(())
        try:
            assert x.__next__() and False
        except StopIteration as e:
            outer = e
            try:
                assert x.__next__() and False
            except StopIteration as nested:
                newer = nested
                assert nested.__context__ is outer
        """)
    for preamble in (False, True):
        raised, scope, calls, _, _ = execute(nested, preamble, exception_object=True)
        assert raised is None and calls == ["iter", "__next__", "__next__"]
        assert scope["newer"].__context__ is scope["outer"] and "e" not in scope and "nested" not in scope
    yield nested, "#guard !(compile pythonSource).isOk"


def controls():
    source = dedent("""
        x = iter((5, 6, 7))
        pull = x.__next__
        alias = iter(x)
        x = iter((11,))
        assert pull() == 5
        sixth = next(alias)
        assert sixth == 6
        assert alias.__next__() == 7
        assert x.__next__() == 11
        """)
    for preamble in (False, True):
        outcome, scope, calls, errors, _ = execute(source, preamble)
        assert outcome is None and errors == [] and scope["sixth"] == 6
        assert scope["pull"].__self__ is scope["alias"] and scope["alias"] is not scope["x"]
        assert calls == ["iter", "iter", "iter", "__next__", "next", "__next__", "__next__"]
    yield source, """
#guard verifyIterator pythonSource .normal
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("iter", .ok (.tupleIterator ⟨1⟩)), ("iter", .ok (.tupleIterator ⟨2⟩)),
   ("pull", .ok (.int 5)), ("next", .ok (.int 6)), ("alias.__next__", .ok (.int 7)),
   ("x.__next__", .ok (.int 11))] 7 [.tupleIteratorData [], .tupleIteratorData []]
  [("pull", .boundIteratorNext ⟨1⟩), ("alias", .tupleIterator ⟨1⟩), ("x", .tupleIterator ⟨2⟩)]
"""

    for condition, expected in (("== 8", 5), ('== "five"', 5), ("and False", 5)):
        source = f"""x = iter((5, 6))
try:
    assert x.__next__() {condition}
except AssertionError:
    after = next(x)
assert after == 6
"""
        for preamble in (False, True):
            outcome, scope, calls, errors, _ = execute(source, preamble)
            assert outcome is None and scope["after"] == 6 and calls == ["iter", "__next__", "next"]
            assert errors == [(3, AssertionError, ())]
        yield source, f"""
#guard verifyIterator pythonSource .normal
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("x.__next__", .ok (.int {expected})), ("next", .ok (.int 6))]
  3 [.tupleIteratorData []] [("after", .int 6)]
"""

    source = dedent("""
        x = iter(())
        pull = x.__next__
        try:
            assert pull() == missing
        except StopIteration as e:
            saved = e
        assert x.__next__() and False
        """)
    for preamble in (False, True):
        outcome, scope, calls, errors, _ = execute(source, preamble)
        assert outcome == (StopIteration, ()) and scope["saved"].args == ()
        assert calls == ["iter", "__next__", "__next__"] and "e" not in scope
        assert [error[1] for error in errors] == [StopIteration, StopIteration]
    yield source, """
#guard verifyIterator pythonSource (.raised stop)
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("pull", thrown stop), ("x.__next__", thrown stop)]
  3 [.tupleIteratorData []] [("saved", .exceptionInstance (.empty .stopIteration))] ["e"]
"""

    for source, outcome, calls, failure, effects, invocations, heap, bindings in (
        ("x = 17\nassert x.__next__(absent) == 1 // 0\n",
         (AttributeError, ("'int' object has no attribute '__next__'",)), [],
         'Core.Closure.RuntimeError.raisedInstance (.message .attributeError (Core.Text.ofString "\'int\' object has no attribute \'__next__\'"))',
         "[]", 1, "[]", '[( "x", .int 17)]'),
        ("x = iter((5,))\nassert x.__next__(absent) == right_missing\n",
         (NameError, ("name 'absent' is not defined",)), ["iter"],
         '.nameError "absent"', '[("iter", .ok (.tupleIterator ⟨1⟩))]',
         2, "[.tupleIteratorData [.int 5]]", "[]"),
        ("x = iter((5, 6))\nassert x.__next__() == 1 // 0\n",
         (ZeroDivisionError, ("integer division or modulo by zero",)), ["iter", "__next__"],
         ".arithmetic .zeroDivisionError",
         '[("iter", .ok (.tupleIterator ⟨1⟩)), ("x.__next__", .ok (.int 5))]',
         2, "[.tupleIteratorData [.int 6]]", "[]"),
        ("x = iter((5, 6))\nresult = 17\nresult = x.__next__(next(x))\n",
         (TypeError, ("expected 0 arguments, got 1",)), ["iter", "next", "__next__"],
         'typeError "expected 0 arguments, got 1"',
         '[("iter", .ok (.tupleIterator ⟨1⟩)), ("next", .ok (.int 5)), ("x.__next__", thrown failure)]',
         2, "[.tupleIteratorData [.int 6]]", '[("result", .int 17)]'),
    ):
        for preamble in (False, True):
            failure_observed, scope, reached_calls, _, _ = execute(source, preamble)
            assert failure_observed == outcome and reached_calls == calls
            if "result" in scope:
                assert scope["result"] == 17
        yield source, f"""
private def failure : RuntimeError := {failure}
#guard verifyIterator pythonSource (.raised failure) {effects} {invocations} {heap} {bindings}
"""

    source = "x = iter((False,))\nassert x.__next__() and True\n"
    for preamble in (False, True):
        outcome, _, calls, _, _ = execute(source, preamble)
        assert outcome == (AssertionError, ()) and calls == ["iter", "__next__"]
    yield source, """
#guard verifyIterator pythonSource .assertionError
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("x.__next__", .ok (.bool false))] 2 [.tupleIteratorData []]
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    cases = [*controls(), *context_controls()]
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                            [*pin_cases(args.upstream), *cases], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "pin": PIN, "sha256": SHA, "whole_pin_cpython": "normal", "whole_pin_admitted": True,
                      "checked_through": 11,
                      "supplemental_placements": ["builtin", "preamble"], "controls": len(cases)}))


if __name__ == "__main__":
    main()

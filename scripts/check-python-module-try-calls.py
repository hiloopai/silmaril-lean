# SPDX-License-Identifier: MIT
"""Compare checked calls in module try suites with CPython."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from textwrap import dedent


PUBLISHED = runpy.run_path(str(Path(__file__).with_name("check-python-published-classes.py")))
STOCK = PUBLISHED["STOCK"]
PIN = PUBLISHED["PIN"]
SHA = PUBLISHED["SHA"]
LEAN = PUBLISHED["LEAN"] + """
private def trySpace (placement : Seeded.SeedPlacement) (controls : Bool) : Namespace :=
  let space := publishedSpace placement controls
  let space := { space with builtins := ("NameError", .exceptionClass .nameError) :: space.builtins }
  let space := if controls then { space with builtins := [("TypeError", .exceptionClass .typeError),
    ("Exception", .exceptionClass .exception)] ++ space.builtins } else space
  match placement with
  | .builtin => { space with builtins := ("___assertFail", .helper .assertFail) :: space.builtins }
  | .preamble => space.bindGlobal "___assertFail" (.helper .assertFail)

private def compareTryInvocations {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (rows : CodeRows) : Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .calling invocation rest => do
    let saved ← compareInvocation rows table invocation
    (compareTryInvocations table rows fuel (advance table (.calling saved rest)).2).map (· + 1)
  | fuel + 1, .trying (.calling invocation steps phase fresh) rest => do
    let saved ← compareInvocation rows table invocation
    let residual := (advance table (.trying (.calling saved steps phase fresh) rest)).2
    (compareTryInvocations table rows fuel residual).map (· + 1)
  | fuel + 1, state => compareTryInvocations table rows fuel (advance table state).2

private def tryRun (source : Source.Module) (expected : Completion) (frontier invocations : Nat)
    (calls : List String) (errors : List (String × Core.Closure.RuntimeError))
    (cells : List (Nat × Value) := []) (bindings : Bindings := []) (absent : List String := [])
    (controls : Bool := true) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := trySpace placement controls
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
    let (_, state) := runPrefix compiled.table 512 initial
    let .finished ordinary completion := state | return false
    let result := Seeded.run space compiled startingHeap
    let wanted : Except Seeded.ModuleFailure Unit := match expected with
      | .normal => .ok ()
      | .raised error => .error (.raised (.runtime error))
      | _ => .error .unsupported
    let bound name := (ordinary.globals name).map Seeded.seededValue
    return compareTryInvocations compiled.table rows 512 initial == some invocations &&
      completion == expected && result.completion == wanted &&
      result.residual.builtins == space.builtins && ordinary.heap.next == frontier && result.heap.next == frontier &&
      heapView ordinary.heap == heapView result.heap && result.calls.map (·.callee) == calls &&
      result.calls.all (·.observation.caught.isNone) &&
      result.calls.filterMap (fun call => match call.observation.result with
        | .ok _ => none
        | .error (.raised (.runtime error)) => some (call.callee, error)
        | .error _ => some (call.callee, .noActiveException)) == errors &&
      cells.all (fun (address, value) => (result.heap.contents address).map Seeded.seededValue == some value) &&
      bindings.all (fun (name, value) => bound name == some value && result.residual.lookupGlobal name == some value) &&
      absent.all (fun name => (bound name).isNone && (result.residual.lookupGlobal name).isNone)
  return verify .builtin && verify .preamble
"""


def execute(source, pinned, preamble, *, full_pin=False, probe=None):
    stock = {"__build_class__": builtins.__build_class__, "isinstance": isinstance, "NameError": NameError}
    if not full_pin:
        stock.update(object=object, Exception=Exception, TypeError=TypeError, AssertionError=AssertionError)
    scope = {"__builtins__": stock, "__name__": "checked_classes"}
    (scope if preamble else stock).update(pinned if not full_pin else {
        name: pinned[name] for name in ("___assertTrue", "___assertFail")})
    filename = "<module try calls>"
    allocations, failures = [], []

    def count(code, offset, callee, first_argument):
        if code.co_filename == filename and callee is object:
            allocations.append(code.co_name)

    def trace(frame, event, arg):
        if frame.f_code.co_filename == filename:
            if event == "exception":
                failures.append((frame.f_lineno, arg[0].__name__, str(arg[1])))
            if probe is not None and frame.f_code.co_name == "__init__" and event == "return":
                probe.append(frame.f_locals["self"])
        return trace

    previous = sys.gettrace()
    sys.monitoring.use_tool_id(4, "module try calls")
    sys.monitoring.register_callback(4, sys.monitoring.events.CALL, count)
    sys.monitoring.set_events(4, sys.monitoring.events.CALL)
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), scope)
    except (NameError, TypeError, AssertionError) as error:
        outcome = error
    else:
        outcome = None
    finally:
        sys.settrace(previous)
        sys.monitoring.set_events(4, 0)
        sys.monitoring.register_callback(4, sys.monitoring.events.CALL, None)
        sys.monitoring.free_tool_id(4)
    return outcome, scope, len(allocations), failures


def pin_case(raw, placements):
    for helpers, preamble in placements:
        error, scope, allocations, failures = execute(raw, helpers, preamble, full_pin=True)
        assert error is None and allocations == 0 and "C" not in scope and "c" not in scope
        assert type(scope["s"]) is scope["S"] and scope["S"].__base__.__qualname__ == "f.<locals>.C"
        assert failures == [(18, "NameError", "name 'C' is not defined")]
    return raw, """#guard tryRun pythonSource .normal 5 4 ["f", "S", "isinstance", "___assertTrue", "C"]
  [("C", .nameError "C")]
  [(3, .linkedInstanceData ⟨⟨3⟩, ⟨2⟩⟩ (some ⟨4⟩)), (4, .dictionaryData [])]
  [("s", .linkedInstance ⟨⟨3⟩, ⟨2⟩⟩)] ["C", "c"] false
#guard publishedFixed pythonSource"""


def controls(placements):
    source = dedent("""
        def factory():
            class C:
                pass
            return C
        S = factory()
        NameError = 99
        try:
            result = S()
        except NameError:
            wrong = 1
        else:
            marker = object()
        tail = 9
        """)
    for helpers, preamble in placements:
        error, scope, allocations, _ = execute(source, helpers, preamble)
        assert error is None and allocations == 1 and type(scope["result"]) is scope["S"]
        assert type(scope["marker"]) is object and scope["tail"] == 9 and "wrong" not in scope
    yield source, """#guard tryRun pythonSource .normal 5 3 ["factory", "S", "object"] []
  [(4, .stockObject ⟨4⟩)] [("result", .linkedInstance ⟨⟨2⟩, ⟨1⟩⟩),
    ("marker", .stockObject ⟨4⟩), ("tail", .int 9)] ["wrong"]"""

    source = dedent("""
        result = 17
        try:
            before = object()
            result = missing(object())
        except TypeError:
            wrong = 1
        except NameError as caught:
            kept = caught
        else:
            wrong = 2
        finally:
            after = object()
        tail = 9
        """)
    for helpers, preamble in placements:
        error, scope, allocations, _ = execute(source, helpers, preamble)
        assert error is None and allocations == 2 and scope["result"] == 17
        assert type(scope["kept"]) is NameError and scope["kept"].args == ("name 'missing' is not defined",)
        assert scope["before"] is not scope["after"] and scope["tail"] == 9
        assert "wrong" not in scope and "caught" not in scope
    yield source, """#guard tryRun pythonSource .normal 3 3 ["object", "object"] []
  [(1, .stockObject ⟨1⟩), (2, .stockObject ⟨2⟩)]
  [("result", .int 17), ("kept", .exceptionInstance (.message .nameError
    (Core.Text.ofString "name 'missing' is not defined"))), ("tail", .int 9)] ["caught", "wrong"]"""

    source = dedent("""
        def factory():
            class C:
                def __init__(self, x):
                    self.saved = x
                    return missing
            return C
        S = factory()
        result = 17
        try:
            result = S(6)
        except NameError:
            handled = object()
        else:
            ___assertFail()
        tail = 9
        """)
    for helpers, preamble in placements:
        reached = []
        error, scope, allocations, _ = execute(source, helpers, preamble, probe=reached)
        assert error is None and allocations == 1 and scope["result"] == 17 and scope["tail"] == 9
        assert len(reached) == 1 and reached[0].__dict__ == {"saved": 6}
    yield source, """#guard tryRun pythonSource .normal 5 3 ["factory", "S", "object"] [("S", .nameError "missing")]
  [(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ (some ⟨3⟩)),
   (3, .dictionaryData [(.text (Core.Text.ofString "saved"), .int 6)]), (4, .stockObject ⟨4⟩)]
  [("result", .int 17), ("handled", .stockObject ⟨4⟩), ("tail", .int 9)]"""

    for setup, handler, expected, error in (
        ("NameError = TypeError\n", "NameError", ("NameError", "name 'missing' is not defined"), '.nameError "missing"'),
        ("NameError = 4\n", "NameError", ("TypeError", "catching classes that do not inherit from BaseException is not allowed"),
         ".invalidHandlerClass"),
        ("", "MissingFilter", ("NameError", "name 'MissingFilter' is not defined"), '.nameError "MissingFilter"'),
    ):
        source = setup + f"""result = 17
try:
    result = missing()
except {handler}:
    wrong = 1
else:
    wrong = 2
finally:
    cleanup = object()
tail = 9
"""
        for helpers, preamble in placements:
            outcome, scope, allocations, _ = execute(source, helpers, preamble)
            assert (type(outcome).__name__, str(outcome)) == expected
            assert scope["result"] == 17 and allocations == 1 and "wrong" not in scope and "tail" not in scope
        yield source, f"""#guard tryRun pythonSource (.raised ({error})) 2 2 ["missing", "object"]
  [("missing", .nameError "missing")] [(1, .stockObject ⟨1⟩)]
  [("result", .int 17), ("cleanup", .stockObject ⟨1⟩)] ["wrong", "tail"]"""

    for setup, statement, handler, outcome, error in (
        ("", "___assertFail()", "AssertionError", ("AssertionError", ""),
         'Core.Closure.assertFailError (Core.Text.ofString "")'),
        ("___assertFail = 7\n", "___assertFail()", "TypeError", ("TypeError", "'int' object is not callable"), ".notCallable"),
        ("", "missing_else()", "NameError", ("NameError", "name 'missing_else' is not defined"), '.nameError "missing_else"'),
    ):
        source = setup + f"""try:
    result = object()
except {handler}:
    wrong = 1
else:
    {statement}
finally:
    cleanup = object()
tail = 9
"""
        callee = statement.split("(")[0]
        for helpers, preamble in placements:
            failure, scope, allocations, _ = execute(source, helpers, preamble)
            assert (type(failure).__name__, str(failure)) == outcome and allocations == 2
            assert scope["result"] is not scope["cleanup"] and "wrong" not in scope and "tail" not in scope
            if outcome[0] == "AssertionError":
                assert failure.args == ("",)
        yield source, f"""#guard tryRun pythonSource (.raised ({error})) 3 3
  ["object", "{callee}", "object"] [("{callee}", {error})]
  [(1, .stockObject ⟨1⟩), (2, .stockObject ⟨2⟩)]
  [("result", .stockObject ⟨1⟩), ("cleanup", .stockObject ⟨2⟩)] ["wrong", "tail"]"""

    source = dedent("""
        try:
            absent()
        except NameError:
            handler_error()
        except Exception:
            wrong = 1
        else:
            wrong = 2
        finally:
            cleanup = object()
        tail = 9
        """)
    for helpers, preamble in placements:
        failure, scope, allocations, _ = execute(source, helpers, preamble)
        assert type(failure) is NameError and failure.name == "handler_error" and allocations == 1
        assert "wrong" not in scope and "tail" not in scope
    yield source, """#guard tryRun pythonSource (.raised (.nameError "handler_error")) 2 3
  ["absent", "handler_error", "object"] [("absent", .nameError "absent"), ("handler_error", .nameError "handler_error")]
  [(1, .stockObject ⟨1⟩)] [("cleanup", .stockObject ⟨1⟩)] ["wrong", "tail"]"""

    source = dedent("""
        def factory(a):
            def retained(b):
                return a + b
            return retained
        try:
            called = factory(4)
        except NameError:
            wrong = 1
        else:
            ___assertEqual(called(5), 9)
        ___assertEqual(called(6), 10)
        tail = 9
        """)
    for helpers, preamble in placements:
        error, scope, allocations, _ = execute(source, helpers, preamble)
        assert error is None and allocations == 0 and scope["tail"] == 9 and "wrong" not in scope
    yield source, """#guard tryRun pythonSource .normal 3 3
  ["factory", "called", "___assertEqual", "called", "___assertEqual"] []
  [(1, .int 4), (2, .closureTupleData [⟨1⟩])] [("tail", .int 9)] ["wrong"]"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    basis, preamble = STOCK["PRIOR"]["pinned_helpers"](args.upstream, ("___assertTrue", "___assertFail"))
    placements = ((basis, False), (preamble, True))
    raw = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, SHA)
    pin = pin_case(raw, placements)
    cases = list(controls(placements))
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), [pin, *cases], LEAN,
                                            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "sha256": SHA, "full_pin_admitted": True, "full_pin_completed": True,
                      "supplemental_placements": ["builtin", "preamble"], "handled_name_error_line": 18,
                      "fixed_profiles_stop": "NameError: __build_class__ not found", "controls": len(cases)}))


if __name__ == "__main__":
    main()

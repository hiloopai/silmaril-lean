# SPDX-License-Identifier: MIT
"""Compare class-valued call results and bound linked methods with CPython."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


CLASSES = runpy.run_path(str(Path(__file__).with_name("check-python-linked-classes.py")))
STOCK = CLASSES["STOCK"]
PIN = "tests/python/programs/original/lambda-py/python-reference/scope/bound-and-free.py"
SHA = "15166b38aa011c5872f7385843fda59066a75a49eb8a4e830586ffbf1224daab"
LEAN = CLASSES["LEAN"] + """
open Core.Closure (Heap)
open Core.Closure.Finite.Executor (CodeRows)

private def tableOf (heap : Heap) : HeapTable :=
  (List.range heap.next).foldl (fun table address =>
    match heap.contents address with
    | some value => (table.write ⟨address⟩ value).getD table
    | none => table) { (HeapTable.empty.reserve heap.next) with globalWrites := heap.globalWrites }

private def compareInvocation (rows : CodeRows) (table : Core.Closure.Executor.CodeTable)
    (invocation : Core.Module.Functions.Invocation) : Option Core.Module.Functions.Invocation := do
  let .running heap frame body stack := invocation.state | none
  let source := tableOf heap
  if heapView heap != heapView source.project then none else do
    let (ordinaryEvents, saved) := invocation.runPrefix table 512
    let (finiteEvents, finite) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
      invocation.classBuilder 512 (.running ⟨source, frame⟩ body stack)
    let .finished ordinaryHeap ordinaryResult := saved.state | none
    let .finished otherHeap otherResult := finite | none
    if ordinaryEvents.map eventView == finiteEvents.map eventView &&
      reprStr ordinaryResult == reprStr otherResult && ordinaryHeap.next == otherHeap.next &&
      heapView ordinaryHeap == heapView otherHeap.project then some saved else none

private def compareInvocations {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (rows : CodeRows) : Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .calling invocation rest => do
    let saved ← compareInvocation rows table invocation
    (compareInvocations table rows fuel (advance table (.calling saved rest)).2).map (· + 1)
  | fuel + 1, state => compareInvocations table rows fuel (advance table state).2

private def linkedModule (source : Source.Module) (expected : Completion) (frontier invocations : Nat)
    (classes : List ClassView) (calls : List String) (cells : List (Nat × Value) := [])
    (bindings : Bindings := []) (object : Bool := true) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := Seeded.legacySeed placement
    let space := if object then Seeded.stockObjectSeed space else space
    let space := Seeded.linkedClassSeed space (Core.Text.ofString "checked_classes")
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
    let (_, state) := runPrefix compiled.table 512 initial
    let .finished ordinary completion := state | return false
    let seeded := Seeded.run space compiled startingHeap
    let outcome : Except Seeded.ModuleFailure Unit := match expected with
      | .normal => .ok ()
      | .raised error => .error (.raised (.runtime error))
      | _ => .error .unsupported
    return compareInvocations compiled.table rows 512 initial == some invocations &&
      completion == expected && seeded.completion == outcome && seeded.residual.builtins == space.builtins &&
      ordinary.heap.next == frontier && seeded.heap.next == frontier && heapView ordinary.heap == heapView seeded.heap &&
      classView ordinary.heap == classes && seeded.calls.map (·.callee) == calls &&
      seeded.calls.all (·.observation.caught.isNone) &&
      cells.all (fun (address, value) => (seeded.heap.contents address).map Seeded.seededValue == some value) &&
      bindings.all (fun (name, value) => (ordinary.globals name).map Seeded.seededValue == some value &&
        seeded.residual.lookupGlobal name == some value)
  return verify .builtin && verify .preamble

private def fixedStops (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished ordinary (.raised .missingBuildClass) := state | return false
  return heapView ordinary.heap == [some (.int 3)] && (ordinary.globals "inst").isNone &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all fun space =>
      let seeded := Seeded.run space compiled
      seeded.completion == .error (.raised (.runtime .missingBuildClass)) &&
      heapView seeded.heap == [some (.int 3)] && seeded.residual.builtins == space.builtins &&
      (seeded.residual.lookupGlobal "inst").isNone && seeded.calls.map (·.callee) == ["f"]

private def pinnedReceipts (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
    let space := Seeded.linkedClassSeed (Seeded.legacySeed placement) (Core.Text.ofString "checked_classes")
    let result := Seeded.run space compiled startingHeap
    let receipts : List Result := result.calls.map (fun call => call.observation.result)
    match receipts with
    | [.ok (.linkedClass definition), .ok (.linkedInstance instanceValue), .ok (.int 3), .ok .none] =>
      instanceValue == ⟨⟨3⟩, ⟨2⟩⟩ && definition.identity.address == 2 &&
      definition.method.any (fun (name, fn) => name == "m" && fn.captures.toList == [⟨1⟩])
    | _ => false
"""


def pin_case(upstream, placements):
    raw = STOCK["SUITE"]["pinned_source"](upstream, PIN, SHA)
    for helpers, preamble in placements:
        helper = helpers["___assertEqual"]
        scope = {"__name__": "checked_classes", "__builtins__": {"__build_class__": builtins.__build_class__}}
        (scope if preamble else scope["__builtins__"])["___assertEqual"] = helper
        events = []

        def trace(frame, event, value):
            if frame.f_code.co_filename == PIN and event == "return" and frame.f_code.co_name in ("f", "m"):
                events.append((frame.f_code.co_name, dict(frame.f_locals), value))
            if frame.f_code is helper.__code__ and event == "call":
                events.append(("equal", frame.f_locals["self"], frame.f_locals["other"]))
            return trace

        saved_trace = sys.gettrace()
        sys.settrace(trace)
        try:
            exec(compile(raw, PIN, "exec", dont_inherit=True, optimize=0), scope)
        finally:
            sys.settrace(saved_trace)
        inst = scope["inst"]
        cls = type(inst)
        assert events == [("f", {"x": 3, "C": cls}, cls), ("m", {"self": inst, "x": 3}, 3), ("equal", 3, 3)]
        assert inst.__dict__ == {} and cls.__dict__["a"] == 3
        assert inst.m.__self__ is inst and inst.m.__func__ is cls.m
        assert cls.m.__closure__[0].cell_contents == 3 and cls.m.__code__.co_freevars == ("x",)

    for helpers, preamble in [(None, False), *placements]:
        scope = {"__builtins__": {}}
        if helpers:
            (scope if preamble else scope["__builtins__"]).update(helpers)
        try:
            exec(compile(raw, PIN, "exec", dont_inherit=True, optimize=0), scope)
        except NameError as error:
            assert str(error) == "__build_class__ not found" and "inst" not in scope
        else:
            raise AssertionError("missing builder did not stop the factory")

    return raw, """#guard linkedModule pythonSource .normal 5 2 [(2, "C", none, [("a", .int 3)])]
  ["f", "f()", "inst.m", "___assertEqual"]
  [(1, .int 3), (3, .linkedInstanceData ⟨⟨3⟩, ⟨2⟩⟩ (some ⟨4⟩)), (4, .dictionaryData [])]
  [("inst", .linkedInstance ⟨⟨3⟩, ⟨2⟩⟩)] false
#guard pinnedReceipts pythonSource
#guard fixedStops pythonSource"""


def control_cases(placements):
    execute = CLASSES["run_python"]
    source = """def factory(x):
    class C:
        def __init__(self, y, ignored):
            value = x + y
            self.value = value
    return C

create = factory
inst = create(6)(4, object())
answer = inst.value
"""
    for helpers, preamble in placements:
        trace = []
        outcome, scope, _, calls, count, _ = execute(source, helpers, preamble, construction=trace)
        assert outcome is None and count == 1 and not calls and scope["answer"] == 10
        assert [event[0] for event in trace] == ["object", "construct", "call", "return"]
        assert trace[2][1]["self"] is scope["inst"]
    yield source, """#guard linkedModule pythonSource .normal 6 1 [(2, "C", none, [])]
  ["create", "object", "create()"] [(3, .stockObject ⟨3⟩),
    (4, .linkedInstanceData ⟨⟨4⟩, ⟨2⟩⟩ (some ⟨5⟩)),
    (5, .dictionaryData [(.text (Core.Text.ofString "value"), .int 10)])]
  [("answer", .int 10)]"""

    source = """def factory(x):
    class C:
        def method(self, y):
            self.seen = y
            return x + y
    return C

first = factory(4)()
old = first
saved = old.method
first = factory(70)()
answer = saved(3)
"""
    for helpers, preamble in placements:
        outcome, scope, _, calls, count, _ = execute(source, helpers, preamble)
        assert outcome is None and count == 0 and not calls and scope["answer"] == 7
        assert scope["saved"].__self__ is scope["old"] and scope["old"] is not scope["first"]
        assert scope["old"].__dict__ == {"seen": 3} and scope["first"].__dict__ == {}
    yield source, """#guard linkedModule pythonSource .normal 9 3 [(2, "C", none, []), (6, "C", none, [])]
  ["factory", "factory()", "factory", "factory()", "saved"]
  [(4, .dictionaryData [(.text (Core.Text.ofString "seen"), .int 3)]), (8, .dictionaryData [])]
  [("answer", .int 7), ("old", .linkedInstance ⟨⟨3⟩, ⟨2⟩⟩),
   ("first", .linkedInstance ⟨⟨7⟩, ⟨6⟩⟩)]"""

    source = """def factory():
    class Clears:
        def clear(self):
            return 19
    return Clears

def other():
    class Gets:
        def get(self, key, default):
            return default
    return Gets

first = factory()()
second = other()()
cleared = first.clear()
value = second.get("key", 80)
first = {1: 2}
first.clear()
"""
    for helpers, preamble in placements:
        outcome, scope, _, calls, count, _ = execute(source, helpers, preamble)
        assert outcome is None and count == 0 and not calls
        assert scope["cleared"] == 19 and scope["value"] == 80 and scope["first"] == {}
    yield source, """#guard linkedModule pythonSource .normal 8 4
  [(1, "Clears", none, []), (4, "Gets", none, [])]
  ["factory", "factory()", "other", "other()", "first.clear", "second.get", "first.clear"]
  [(7, .dictionaryData [])] [("cleared", .int 19), ("value", .int 80)]"""

    source = CLASSES["control_source"]("""
        x = 4
        class Base:
            x = 90
            def method(self):
                return x
        class Child(Base):
            pass
        class Scalar(Base):
            method = 40
        x = 7
        inst = Child()
        saved = inst.method
        inst.method = 80
        result = saved()
        scalar = Scalar()
        ___assertEqual(result, 7)
        ___assertEqual(inst.method, 80)
        ___assertEqual(scalar.method, 40)
        """)
    for helpers, preamble in placements:
        outcome, _, _, calls, count, reached = execute(source, helpers, preamble)
        assert outcome is None and count == 0 and calls == [(7, 7), (80, 80), (40, 40)]
        assert reached[0]["saved"].__self__ is reached[0]["inst"]
    yield source, """#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  9 [(2, "Base", none, [("x", .int 90)]), (3, "Child", some 2, []), (4, "Scalar", some 2, [("method", .int 40)])]
  [(1, .int 7), (6, .dictionaryData [(.text (Core.Text.ofString "method"), .int 80)])] [] [] (some [])"""

    source = CLASSES["control_source"]("""
        class C:
            def __call__(self):
                return 9
        x = C()
        saved = x.__call__
        x.__dict__["__call__"] = 80
        first = x()
        second = saved()
        ___assertEqual(x.__call__, 80)
        ___assertEqual(first, 9)
        ___assertEqual(second, 9)
        """)
    for helpers, preamble in placements:
        outcome, _, _, calls, count, _ = execute(source, helpers, preamble)
        assert outcome is None and count == 0 and calls == [(80, 80), (9, 9), (9, 9)]
    yield source, """#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  4 [(1, "C", none, [])] [(3, .dictionaryData [(.text (Core.Text.ofString "__call__"), .int 80)])]
  [] [] (some [])"""

    factory = """def factory():
    class C:
        def method(self, ignored):
            self.saved = 19
            return missing
        data = 7
    return C

"""
    cases = (
        ("answer = missingFactory()(object())", ("NameError", "name 'missingFactory' is not defined"),
         '.nameError "missingFactory"', 1, 0, "[]", '["missingFactory"]', "[]"),
        ("answer = factory(1)(object())",
         ("TypeError", "factory() takes 0 positional arguments but 1 was given"),
         ".positionalArity 0 1", 1, 0, "[]", '["factory"]', "[]"),
        ("answer = factory()(object(), absent)", ("NameError", "name 'absent' is not defined"),
         '.nameError "absent"', 3, 1, '[(1, "C", none, [("data", .int 7)])]',
         '["factory", "object"]', '[(2, .stockObject ⟨2⟩)]'),
        ("answer = factory()(object())", ("TypeError", "C() takes no arguments"),
         'Core.Closure.Class.typeError "C() takes no arguments"', 3, 1, '[(1, "C", none, [("data", .int 7)])]',
         '["factory", "object", "factory()"]', '[(2, .stockObject ⟨2⟩)]'),
    )
    for expression, failure, error, frontier, count, classes, calls, cells in cases:
        source = factory + "answer = 17\n" + expression + "\ntail = 8\n"
        for helpers, preamble in placements:
            outcome, scope, _, effects, actual, _ = execute(source, helpers, preamble)
            assert outcome == failure and actual == count and not effects, (expression, outcome)
            assert scope["answer"] == 17 and "tail" not in scope
        yield source, f"""#guard linkedModule pythonSource (.raised ({error})) {frontier} 1
  {classes} {calls} {cells} [("answer", .int 17)]"""

    source = """def factory(x):
    class C(missingBase):
        data = x
    return C

answer = 17
answer = factory(3)(object())
"""
    for helpers, preamble in placements:
        outcome, scope, _, calls, count, _ = execute(source, helpers, preamble)
        assert outcome == ("NameError", "name 'missingBase' is not defined")
        assert count == 0 and not calls and scope["answer"] == 17
    yield source, """#guard linkedModule pythonSource (.raised (.nameError "missingBase")) 2 1
  [] ["factory"] [(1, .int 3)] [("answer", .int 17)]"""

    for expression, failure, error, count, reached, calls in (
        ("inst.absent(object())", ("AttributeError", "'C' object has no attribute 'absent'"),
         '(.raisedInstance (.message .attributeError (Core.Text.ofString "\'C\' object has no attribute \'absent\'")))',
         0, False, '["factory", "factory()"]'),
        ("___assertEqual(inst.absent, object())", ("AttributeError", "'C' object has no attribute 'absent'"),
         '(.raisedInstance (.message .attributeError (Core.Text.ofString "\'C\' object has no attribute \'absent\'")))',
         0, False, '["factory", "factory()"]'),
        ("inst.method(absent, object())", ("NameError", "name 'absent' is not defined"),
         '.nameError "absent"', 0, False, '["factory", "factory()"]'),
        ("inst.data(object())", ("TypeError", "'int' object is not callable"),
         ".notCallable", 1, False, '["factory", "factory()", "object", "inst.data"]'),
        ("inst.method(object(), 2)",
         ("TypeError", "factory.<locals>.C.method() takes 2 positional arguments but 3 were given"),
         ".positionalArity 2 3", 1, False, '["factory", "factory()", "object", "inst.method"]'),
        ("inst.method(object())", ("NameError", "name 'missing' is not defined"),
         '.nameError "missing"', 1, True, '["factory", "factory()", "object", "inst.method"]'),
    ):
        source = factory + f"inst = factory()()\nanswer = 17\nanswer = {expression}\ntail = 8\n"
        for helpers, preamble in placements:
            outcome, scope, _, effects, actual, _ = execute(source, helpers, preamble)
            assert outcome == failure and actual == count and not effects, (expression, outcome)
            assert scope["inst"].__dict__ == ({"saved": 19} if reached else {})
            assert scope["answer"] == 17 and "tail" not in scope
        dictionary = "[(.text (Core.Text.ofString \"saved\"), .int 19)]" if reached else "[]"
        allocation = ", (4, .stockObject ⟨4⟩)" if count else ""
        yield source, f"""#guard linkedModule pythonSource (.raised ({error})) {4 + count} 2
  [(1, "C", none, [("data", .int 7)])] {calls}
  [(3, .dictionaryData {dictionary}){allocation}] [("answer", .int 17)]"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    basis, preamble = STOCK["PRIOR"]["pinned_helpers"](args.upstream, ("___assertTrue", "___assertFalse"))
    placements = ((basis, False), (preamble, True))
    pin = pin_case(args.upstream, placements)
    cases = list(control_cases(placements))
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), [pin, *cases], LEAN,
                                            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "pin_sha256": SHA, "pin_admitted": True,
                      "supplemental_placements_completed": ["builtin", "preamble"],
                      "assertion_pair": [3, 3], "controls": len(cases),
                      "fixed_profiles_error": "NameError: __build_class__ not found"}))


if __name__ == "__main__":
    main()

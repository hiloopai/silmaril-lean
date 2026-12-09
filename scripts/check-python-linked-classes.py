# SPDX-License-Identifier: MIT
"""Check the linked class namespace, base preparation and live instance dictionary."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from textwrap import dedent


ATTR = runpy.run_path(str(Path(__file__).with_name("check-python-linked-stock-hasattr.py")))
STOCK = ATTR["STOCK"]
PIN = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
SHA = "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d"
LEAN = ATTR["LEAN"] + """
private abbrev ClassView := Nat × String × Option Nat × Core.Closure.Class.Fields

private def classView (heap : Core.Closure.Heap) : List ClassView :=
  (List.range heap.next).filterMap fun address =>
    match heap.contents address with
    | some (.linkedClass definition) =>
      if address == definition.identity.address then
        some (address, definition.name, definition.base.map (·.address), definition.attributes)
      else none
    | _ => none

private def heapView (heap : Core.Closure.Heap) : List (Option Value) :=
  (List.range heap.next).map (fun address => (heap.contents address).map Seeded.seededValue)

private def classSpace (placement : Seeded.SeedPlacement) (builder : String) (moduleName : Bool)
    (globals : Bindings := []) : Namespace :=
  let space := attrSpace placement true true
  let space := { space with builtins :=
    [("AttributeError", .exceptionClass .attributeError), ("TypeError", .exceptionClass .typeError)] ++ space.builtins }
  let space := match builder with
    | "stock" => Seeded.linkedClassSeed space (Core.Text.ofString "checked_classes")
    | "masked" => { space with builtins := ("__build_class__", .int 7) :: space.builtins }
    | _ => space
  let space := if moduleName then space.bindGlobal "__name__" (.text (Core.Text.ofString "checked_classes"))
    else space.unbindGlobal "__name__"
  globals.foldl (fun current (name, value) => current.bindGlobal name value) space

private def initReturns (heap : Core.Closure.Heap) (events : List Core.Closure.Executor.Event) :
    List (Option (Except Core.Closure.RuntimeError Value)) :=
  (events.zip events.tail).filterMap fun (enter, next) =>
    match enter with
    | .enter (.function fn) =>
      if (List.range heap.next).any (fun address =>
          match heap.contents address with
          | some (.linkedClass definition) => definition.method.any fun (name, method) =>
              name == "__init__" && decide (method = fn)
          | _ => false) then
        some (match next with
          | .resume result => some (result.map Seeded.seededValue)
          | _ => none)
      else none
    | _ => none

open Core.Closure.Finite (HeapTable)
open Core.Closure.Finite.Executor (CodeRows)

private def firstInvocation {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable) :
    Nat → Compile.ModuleEntry.Functions.Run.State scope → Option Core.Module.Functions.Invocation
  | _, .calling invocation _ => some invocation
  | 0, _ => none
  | fuel + 1, state => firstInvocation table fuel (advance table state).2

private def eventView : Core.Closure.Executor.Event → String
  | .enter value => "enter " ++ reprStr (Seeded.seededValue value)
  | .resume result => "resume " ++ reprStr (result.map Seeded.seededValue)
  | .complete result => "complete " ++ reprStr (result.map Seeded.seededValue)
  | .fault failure => "fault " ++ reprStr failure

private def finiteMatches {source : Source.Module} (compiled : Compiled source) (space : Namespace) : Bool := Id.run do
  let some invocation := firstInvocation compiled.table 512
    (.ready (Seeded.callbackSession space startingHeap) compiled.instructions) | return false
  let .running initial frame body stack := invocation.state | return false
  let heap := (HeapTable.empty.reserve 1).bind ⟨0⟩ (.int 37) (by decide)
  if initial.next != heap.next || heapView initial != heapView heap.project then return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let (ordinaryEvents, ordinary) := invocation.runPrefix compiled.table 512
  let (finiteEvents, finite) := Core.Closure.Finite.Executor.runPrefixWith
    rows invocation.globals invocation.classBuilder 512 (.running ⟨heap, frame⟩ body stack)
  let .finished ordinaryHeap ordinaryResult := ordinary.state | return false
  let .finished finiteHeap finiteResult := finite | return false
  return ordinaryEvents.map eventView == finiteEvents.map eventView &&
    reprStr (ordinaryResult.map Seeded.seededValue) == reprStr (finiteResult.map Seeded.seededValue) &&
    ordinaryHeap.next == finiteHeap.next && heapView ordinaryHeap == heapView finiteHeap.project

private def classRun (source : Source.Module) (entry builder : String) (moduleName : Bool)
    (expected : Completion) (outcome : Result) (frontier : Nat) (classes : List ClassView)
    (cells : List (Nat × Value) := []) (earlier : List (String × Result) := [])
    (globals : Bindings := [])
    (initializers : Option (List (Option (Except Core.Closure.RuntimeError Value))) := none) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := classSpace placement builder moduleName globals
    let (events, state) := runPrefix compiled.table 512
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished ordinary completion := state | return false
    let seeded := Seeded.run space compiled startingHeap
    return completion == expected &&
      seeded.completion == (outcome.map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall) &&
      ordinary.heap.next == frontier && seeded.heap.next == frontier &&
      heapView ordinary.heap == heapView seeded.heap &&
      classView seeded.heap == classes &&
      (initializers.map (· == initReturns ordinary.heap events && finiteMatches compiled space)).getD true &&
      (seeded.heap.contents 0).map Seeded.seededValue == some (.int 37) &&
      cells.all (fun (address, value) => (seeded.heap.contents address).map Seeded.seededValue == some value) &&
      seeded.residual.builtins == space.builtins &&
      (seeded.residual.lookupGlobal "tail").isSome == (outcome.isOk && entry == "exercise") &&
      (ordinary.globals "tail").isSome == (outcome.isOk && entry == "exercise") &&
      seeded.calls.all (·.observation.caught.isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) == earlier ++ [(entry, outcome)]
  return verify .builtin && verify .preamble
"""


def control_source(body, setup=""):
    return setup + "def exercise():\n" + "".join(
        "    " + line if line.strip() else line for line in dedent(body).strip("\n").splitlines(keepends=True)
    ) + "\nexercise()\ntail = 9\n"


def run_python(source, helpers, preamble, *, builder="stock", module_name=True, globals=None,
               construction=None):
    stock = {"object": object, "type": type, "hasattr": hasattr,
             "AttributeError": AttributeError, "TypeError": TypeError}
    if builder == "stock":
        stock["__build_class__"] = builtins.__build_class__
    elif builder == "masked":
        stock["__build_class__"] = 7
    scope = {"__builtins__": stock}
    if module_name:
        scope["__name__"] = "checked_classes"
    scope.update(globals or {})
    (scope if preamble else stock).update(helpers)
    helper_codes = {helpers[name].__code__: arity for name, arity in
                    (("___assertEqual", ("self", "other")), ("___assertTrue", ("self",)),
                     ("___assertFalse", ("self",)))}
    filename = "<linked class differential>"
    class_bodies, receipts, allocations, reached = [], [], [], []

    def trace(frame, event, arg):
        if (construction is not None and frame.f_code.co_filename == filename and
                frame.f_code.co_name == "__init__" and event in ("call", "return", "exception")):
            construction.append((event, dict(frame.f_locals), arg))
        if event == "call" and frame.f_code in helper_codes:
            receipts.append(tuple(frame.f_locals[n] for n in helper_codes[frame.f_code]))
        if frame.f_code.co_filename == filename and event == "return":
            if not frame.f_code.co_flags & 1 and frame.f_code.co_name != "<module>":
                class_bodies.append((frame.f_code.co_name, dict(frame.f_locals)))
            if frame.f_code.co_name in ("exercise", "test_object_class"):
                reached.append(dict(frame.f_locals))
        return trace

    def count(code, offset, callee, first_argument):
        if code.co_filename == filename and callee is object:
            assert first_argument is sys.monitoring.MISSING
            allocations.append(code.co_name)
            if construction is not None:
                construction.append(("object", code.co_name))
        elif (construction is not None and code.co_filename == filename and
              isinstance(callee, type) and callee.__module__ == "checked_classes"):
            construction.append(("construct", callee.__name__))

    saved = sys.gettrace()
    sys.monitoring.use_tool_id(4, "linked class operands")
    sys.monitoring.register_callback(4, sys.monitoring.events.CALL, count)
    sys.monitoring.set_events(4, sys.monitoring.events.CALL)
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), scope)
    except (NameError, TypeError, AttributeError, KeyError, AssertionError) as error:
        outcome = (type(error).__name__, str(error))
    else:
        outcome = None
    finally:
        sys.settrace(saved)
        sys.monitoring.set_events(4, 0)
        sys.monitoring.register_callback(4, sys.monitoring.events.CALL, None)
        sys.monitoring.free_tool_id(4)
    return outcome, scope, class_bodies, receipts, len(allocations), reached


def dictionary_entries(values):
    return "[" + ", ".join(f"(.text (Core.Text.ofString {json.dumps(key)}), .int {value})"
                            for key, value in values.items()) + "]"


def pin_cases(upstream, placements):
    raw = STOCK["SUITE"]["pinned_source"](upstream, PIN, SHA)
    lines = raw.splitlines(keepends=True)
    for end, frontier, cells in (
        (20, 5, "[]"),
        (21, 7, '[(5, .linkedInstanceData ⟨⟨5⟩, ⟨4⟩⟩ (some ⟨6⟩)), (6, .dictionaryData [])]'),
        (22, 8, '[(5, .linkedInstanceData ⟨⟨5⟩, ⟨4⟩⟩ (some ⟨6⟩)), (6, .dictionaryData []), (7, .dictionaryData [])]'),
    ):
        source = "".join(lines[:end]) + "\n" + lines[-1]
        for helpers, preamble in placements:
            outcome, _, bodies, calls, count, reached = run_python(source, helpers, preamble)
            assert outcome is None and count == 3
            cls = reached[0]["Cdict"]
            assert cls.__bases__ == (object,) and cls.__module__ == "checked_classes"
            assert bodies[0][0] == "Cdict" and bodies[0][1]["__qualname__"] == "test_object_class.<locals>.Cdict"
            if end >= 21:
                assert type(reached[0]["x"]) is cls and reached[0]["x"].__dict__ == {}
            assert calls == [(object, object), (object, object), (True,), (False,), (False,)] + (
                [({}, {})] if end == 22 else [])
        yield source, f"""#guard classRun pythonSource "test_object_class" "stock" true .normal (.ok .none)
  {frontier} [(4, "Cdict", none, [])] {cells}"""
    for end in range(23, 30):
        source = "".join(lines[:end]) + "\n" + lines[-1]
        values = {"foo": 1}
        if 25 <= end < 27:
            values["bar"] = 2
        for helpers, preamble in placements:
            outcome, _, bodies, calls, count, reached = run_python(source, helpers, preamble)
            assert outcome is None and count == 3 and len(bodies) == 1
            instance = reached[0]["x"]
            assert instance.__dict__ == values and calls[5][0] is instance.__dict__
            assert calls[5][1] == {}
            expected = ([(1, 1)] if end >= 24 else []) + ([(2, 2)] if end >= 26 else [])
            if end >= 28:
                expected += [({"foo": 1}, {"foo": 1})]
                assert calls[-1][0] is instance.__dict__ and calls[-1][1] is not instance.__dict__
            assert calls[6:] == expected
        entries = dictionary_entries(values)
        cells = f"(5, .linkedInstanceData ⟨⟨5⟩, ⟨4⟩⟩ (some ⟨6⟩)), (6, .dictionaryData {entries}), (7, .dictionaryData [])"
        if end >= 28:
            cells += f", (8, .dictionaryData {entries})"
        yield source, f"""#guard classRun pythonSource "test_object_class" "stock" true .normal (.ok .none)
  {9 if end >= 28 else 8} [(4, "Cdict", none, [])] [{cells}]"""
    for end in (32, 33, 34):
        source = "".join(lines[:end]) + "\n" + lines[-1]
        for helpers, preamble in placements:
            construction = []
            outcome, _, bodies, calls, count, reached = run_python(source, helpers, preamble,
                                                                  construction=construction)
            assert outcome is None and count == 3 and [name for name, _ in bodies] == ["Cdict", "F"]
            cls = reached[0]["F"]
            assert cls.__init__.__qualname__ == "test_object_class.<locals>.F.__init__"
            assert calls[-1] == ({"foo": 1}, {"foo": 1})
            if end == 34:
                instance = reached[0]["m"]
                assert type(instance) is cls and instance.__dict__ == {"name": "a"}
                assert [event[0] for event in construction] == [
                    "object", "object", "object", "construct", "construct", "call", "return"]
                enter, leave = construction[-2:]
                assert enter[1] == {"self": instance, "name": "a"}
                assert leave[1] == enter[1] and leave[2] is None
            else:
                assert [event[0] for event in construction] == ["object", "object", "object", "construct"]
        cells = f"""[(5, .linkedInstanceData ⟨⟨5⟩, ⟨4⟩⟩ (some ⟨6⟩)),
    (6, .dictionaryData {dictionary_entries({"foo": 1})}),
    (7, .dictionaryData []), (8, .dictionaryData {dictionary_entries({"foo": 1})})"""
        if end == 34:
            cells += """, (10, .linkedInstanceData ⟨⟨10⟩, ⟨9⟩⟩ (some ⟨11⟩)),
    (11, .dictionaryData [(.text (Core.Text.ofString "name"), .text (Core.Text.ofString "a"))])"""
        returns = "[some (.ok .none)]" if end == 34 else "[]"
        yield source, f"""#guard classRun pythonSource "test_object_class" "stock" true .normal (.ok .none)
  {12 if end == 34 else 10} [(4, "Cdict", none, []), (9, "F", none, [])] {cells}] [] [] (some {returns})"""
    for end in (35, 36, 37, 38, 39, 40, None):
        source = raw if end is None else "".join(lines[:end]) + "\n" + lines[-1]
        last = end or 41
        for helpers, preamble in placements:
            construction = []
            outcome, _, bodies, calls, count, reached = run_python(source, helpers, preamble,
                                                                  construction=construction)
            assert outcome is None and count == 3 and [name for name, _ in bodies] == ["Cdict", "F"]
            instance = reached[0]["m"]
            assert construction[-2][1]["self"] is instance and construction[-1][2] is None
            assert type(instance) is reached[0]["F"]
            assert instance.__dict__ == ({"x": 3} if last < 38 else {})
            assert not hasattr(instance, "name")
            expected = ([(False,)] if last >= 36 else []) + ([(3, 3)] if last >= 37 else [])
            if last >= 39:
                expected += [({}, {})]
                assert calls[-1][0] is instance.__dict__ and calls[-1][1] is not instance.__dict__
            assert calls[9:] == expected
        dictionary = "(some ⟨12⟩)" if last < 38 else "none" if last == 38 else "(some ⟨13⟩)"
        cells = f"""[(5, .linkedInstanceData ⟨⟨5⟩, ⟨4⟩⟩ (some ⟨6⟩)),
    (6, .dictionaryData {dictionary_entries({"foo": 1})}),
    (7, .dictionaryData []), (8, .dictionaryData {dictionary_entries({"foo": 1})}),
    (10, .linkedInstanceData ⟨⟨10⟩, ⟨9⟩⟩ {dictionary}),
    (11, .dictionaryData [(.text (Core.Text.ofString "name"), .text (Core.Text.ofString "a"))]),
    (12, .dictionaryData {dictionary_entries({"x": 3})})"""
        if last >= 39:
            cells += ", (13, .dictionaryData []), (14, .dictionaryData [])"
        yield source, f"""#guard classRun pythonSource "test_object_class" "stock" true .normal (.ok .none)
  {15 if last >= 39 else 13} [(4, "Cdict", none, []), (9, "F", none, [])]
  {cells}] [] [] (some [some (.ok .none)])"""
    yield raw, """#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""


def controls(placements):
    source = control_source("""
        shadow = 99
        free = 7
        def make():
            C = 5
            class C:
                first = shadow
                shadow = 4
                captured = free
                saved = C
                shadow = 6
                last = shadow
            first = C()
            class Child(C):
                pass
            second = Child()
            ___assertEqual(first.__dict__, second.__dict__)
        make()
        """, "shadow = 11\n")
    for helpers, preamble in placements:
        outcome, scope, bodies, calls, _, _ = run_python(source, helpers, preamble)
        assert outcome is None and scope["shadow"] == 11 and scope["tail"] == 9
        assert [name for name, _ in bodies] == ["C", "Child"]
        fields = [(key, value) for key, value in bodies[0][1].items() if not key.startswith("__")]
        assert fields == [("first", 11), ("shadow", 6), ("captured", 7), ("saved", 5), ("last", 6)]
        assert calls == [({}, {})] and calls[0][0] is not calls[0][1]
    yield source, """#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  10 [(4, "C", none, [("first", .int 11), ("shadow", .int 6), ("captured", .int 7),
    ("saved", .int 5), ("last", .int 6)]), (7, "Child", some 4, [])]
  [(2, .closureTupleData [⟨1⟩]), (5, .linkedInstanceData ⟨⟨5⟩, ⟨4⟩⟩ (some ⟨6⟩)),
   (8, .linkedInstanceData ⟨⟨8⟩, ⟨7⟩⟩ (some ⟨9⟩))]"""

    class_cases = [
        ("missing", True, "object()", "pass", ("NameError", "__build_class__ not found"),
         ".missingBuildClass", 0, False),
        ("stock", True, "missingBase", "pass", ("NameError", "name 'missingBase' is not defined"),
         '.nameError "missingBase"', 0, False),
        ("masked", True, "missingBase", "pass", ("NameError", "name 'missingBase' is not defined"),
         '.nameError "missingBase"', 0, False),
        ("masked", True, "object()", "pass", ("TypeError", "'int' object is not callable"),
         ".notCallable", 1, False),
        ("stock", False, "object()", "pass", ("NameError", "name '__name__' is not defined"),
         '.nameError "__name__"', 1, True),
        ("stock", True, "object()", "v = missingBody", ("NameError", "name 'missingBody' is not defined"),
         '.nameError "missingBody"', 1, True),
        ("stock", True, "object()", "v = 4", ("TypeError", "object() takes no arguments"),
         '(Core.Closure.Class.typeError "object() takes no arguments")', 1, True),
        ("stock", True, "7", "v = 4", ("TypeError", "int expected at most 2 arguments, got 3"),
         '(Core.Closure.Class.typeError "int expected at most 2 arguments, got 3")', 0, True),
        ("stock", True, "False", "v = 4", ("TypeError", "bool expected at most 1 argument, got 3"),
         '(Core.Closure.Class.typeError "bool expected at most 1 argument, got 3")', 0, True),
        ("stock", True, "None", "v = 4", ("TypeError", "NoneType takes no arguments"),
         '(Core.Closure.Class.typeError "NoneType takes no arguments")', 0, True),
    ]
    for builder, name, base, body, expected, error, allocations, visited in class_cases:
        source = control_source(f"""
            C = 9
            def held():
                return C
            class C({base}):
                {body}
            """)
        for helpers, preamble in placements:
            outcome, scope, bodies, _, count, reached = run_python(
                source, helpers, preamble, builder=builder, module_name=name, globals={"__build_class__": 8})
            assert (outcome, count, bool(bodies)) == (expected, allocations, visited), (base, outcome, count, bodies)
            assert reached[0]["C"] == 9 and "tail" not in scope
            if visited and body == "v = 4":
                assert bodies[0][1]["v"] == 4
        cells = '[(1, .int 9), (2, .closureTupleData [⟨1⟩])' + (', (3, .stockObject ⟨3⟩)' if allocations else '') + ']'
        yield source, f"""#guard classRun pythonSource "exercise" "{builder}" {str(name).lower()}
  (.raised ({error})) (.error (.raised (.runtime ({error})))) {3 + allocations} [] {cells} []
  [("__build_class__", .int 8)]"""

    source = control_source("""
        base = object
        class C(base):
            pass
        value = C()
        ___assertEqual(value.__dict__, {"x": 1})
        """)
    for helpers, preamble in placements:
        outcome, _, _, calls, _, _ = run_python(source, helpers, preamble, globals={"__build_class__": 8})
        assert outcome is not None and outcome[0] == "AssertionError"
        assert calls == [({}, {"x": 1})]
    yield source, """#guard classRun pythonSource "exercise" "stock" true
  (.raised (.unequalDictionaries [] [(.text (Core.Text.ofString "x"), .int 1)]))
  (.error (.raised (.assertionError (.dictionaryPair [] [(.text (Core.Text.ofString "x"), .int 1)]))))
  5 [(1, "C", none, [])] [(3, .dictionaryData []), (4, .dictionaryData [(.text (Core.Text.ofString "x"), .int 1)])]
  [] [("__build_class__", .int 8)]"""

    source = control_source("""
        class C:
            result = free
        free = 5
        """, "free = 41\n")
    for helpers, preamble in placements:
        outcome, scope, bodies, _, _, reached = run_python(source, helpers, preamble)
        assert outcome == ("NameError",
                           "cannot access free variable 'free' where it is not associated with a value in enclosing scope")
        assert scope["free"] == 41 and "tail" not in scope
        assert len(bodies) == 1 and "result" not in bodies[0][1] and "C" not in reached[0]
    yield source, """#guard classRun pythonSource "exercise" "stock" true
  (.raised (Core.Closure.Class.unboundFreeName "free"))
  (.error (.raised (.runtime (Core.Closure.Class.unboundFreeName "free")))) 2 []"""

    for expression, expected, error, frontier in (
        ('C(object())', ("TypeError", "C() takes no arguments"),
         '(Core.Closure.Class.typeError "C() takes no arguments")', 3),
        ('___assertEqual(missing.__dict__, {})', ("NameError", "name 'missing' is not defined"),
         '.nameError "missing"', 2),
    ):
        source = control_source(f"class C:\n    pass\n{expression}")
        for helpers, preamble in placements:
            outcome, scope, bodies, calls, allocations, _ = run_python(source, helpers, preamble)
            assert outcome == expected and "tail" not in scope and calls == []
            assert [name for name, _ in bodies] == ["C"] and allocations == frontier - 2
        cells = "[(2, .stockObject ⟨2⟩)]" if frontier == 3 else "[]"
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true
  (.raised ({error})) (.error (.raised (.runtime ({error})))) {frontier} [(1, "C", none, [])] {cells}"""

    for body in (
        "@decorator\nclass C:\n    pass",
        "class C(metaclass=builder):\n    pass",
        "class C(object, object):\n    pass",
        "class C:\n    def method(self, default=1):\n        pass",
        "class C:\n    __slots__ = ()",
    ):
        yield control_source(body), "#guard !(compile pythonSource).isOk"


def mutation_controls(placements):
    source = control_source("""
        class Parent:
            field = 7
        class Child(Parent):
            pass
        original = Child()
        alias = original
        cache = original.__dict__
        other = Child()
        original.field = 12
        ___assertEqual(cache, {"field": 12})
        cache["field"] = 15
        ___assertEqual(alias.field, 15)
        ___assertEqual(other.field, 7)
        cache[1] = False
        cache[True] = 18
        cache[0] = None
        del original.__dict__[False]
        del alias.__dict__["field"]
        ___assertEqual(original.field, 7)
        ___assertEqual(cache, {1: 18})
        """)
    for helpers, preamble in placements:
        outcome, scope, _, _, count, reached = run_python(source, helpers, preamble)
        local = reached[0]
        assert outcome is None and count == 0 and scope["tail"] == 9
        assert local["original"] is local["alias"] and local["original"] is not local["other"]
        assert local["cache"] is local["original"].__dict__ and local["other"].__dict__ == {}
        assert list(local["cache"].items()) == [(1, 18)] and type(next(iter(local["cache"]))) is int
    yield source, """#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  9 [(1, "Parent", none, [("field", .int 7)]), (2, "Child", some 1, [])]
  [(3, .linkedInstanceData ⟨⟨3⟩, ⟨2⟩⟩ (some ⟨4⟩)), (4, .dictionaryData [(.int 1, .int 18)]),
   (5, .linkedInstanceData ⟨⟨5⟩, ⟨2⟩⟩ (some ⟨6⟩)), (6, .dictionaryData []),
   (7, .dictionaryData [(.text (Core.Text.ofString "field"), .int 12)]),
   (8, .dictionaryData [(.int 1, .int 18)])]"""

    cases = (
        ("badReceiver.field = badRhs", "NameError", "name 'badRhs' is not defined", '.nameError "badRhs"', 0),
        ("badReceiver.field = object()", "NameError", "name 'badReceiver' is not defined", '.nameError "badReceiver"', 1),
        ("badReceiver[badKey] = badRhs", "NameError", "name 'badRhs' is not defined", '.nameError "badRhs"', 0),
        ("badReceiver[object()] = 4", "NameError", "name 'badReceiver' is not defined", '.nameError "badReceiver"', 0),
        ("badReceiver.__dict__[badKey] = object()", "NameError", "name 'badReceiver' is not defined", '.nameError "badReceiver"', 1),
        ("x.__dict__[badKey] = object()", "NameError", "name 'badKey' is not defined", '.nameError "badKey"', 1),
        ("del badReceiver[object()]", "NameError", "name 'badReceiver' is not defined", '.nameError "badReceiver"', 0),
        ("del x.__dict__[badKey]", "NameError", "name 'badKey' is not defined", '.nameError "badKey"', 0),
        ("del x.__dict__['absent']", "KeyError", "'absent'", '.missingDictionaryKey (.text (Core.Text.ofString "absent"))', 0),
        ("del x.__dict__[True]", "KeyError", "True", '.missingDictionaryKey (.bool true)', 0),
        ("___assertEqual(x.absent, {})", "AttributeError", "'C' object has no attribute 'absent'",
         '.raisedInstance (.message .attributeError (Core.Text.ofString "\'C\' object has no attribute \'absent\'"))', 0),
    )
    for statement, kind, message, error, allocations in cases:
        source = control_source(f"class C:\n    pass\nx = C()\nx.saved = 23\n{statement}")
        for helpers, preamble in placements:
            outcome, scope, _, calls, count, reached = run_python(source, helpers, preamble)
            assert outcome == (kind, message), (statement, outcome)
            assert count == allocations and "tail" not in scope and calls == []
            assert reached[0]["x"].__dict__ == {"saved": 23}
        cells = f"(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ (some ⟨3⟩)), (3, .dictionaryData {dictionary_entries({'saved': 23})})"
        if allocations:
            cells += ", (4, .stockObject ⟨4⟩)"
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true
  (.raised ({error})) (.error (.raised (.runtime ({error})))) {4 + allocations}
  [(1, "C", none, [])] [{cells}]"""

    source = control_source("stock = object()\nstock.__dict__[object()] = object()")
    for helpers, preamble in placements:
        outcome, scope, _, calls, count, _ = run_python(source, helpers, preamble)
        assert outcome == ("AttributeError", "'object' object has no attribute '__dict__'")
        assert count == 2 and "tail" not in scope and not calls
    yield source, """#guard classRun pythonSource "exercise" "stock" true
  (.raised (.raisedInstance (.message .attributeError
    (Core.Text.ofString "'object' object has no attribute '__dict__'"))))
  (.error (.raised (.runtime (.raisedInstance (.message .attributeError
    (Core.Text.ofString "'object' object has no attribute '__dict__'"))))))
  3 [] [(1, .stockObject ⟨1⟩), (2, .stockObject ⟨2⟩)]"""

    name = "父" * 34
    truncated = name.encode()[:100].decode(errors="replace")
    message = f"'{truncated}' object has no attribute 'absent'"
    source = control_source(f"class {name}:\n    pass\nx = {name}()\nresult = x.absent")
    for helpers, preamble in placements:
        outcome, scope, _, calls, count, _ = run_python(source, helpers, preamble)
        assert outcome == ("AttributeError", message) and not calls and count == 0 and "tail" not in scope
    error = f'.raisedInstance (.message .attributeError (Core.Text.ofString {json.dumps(message, ensure_ascii=False)}))'
    yield source, f"""#guard classRun pythonSource "exercise" "stock" true
  (.raised ({error})) (.error (.raised (.runtime ({error})))) 4
  [(1, "{name}", none, [])] [(3, .dictionaryData [])]"""

    for statement in (
        "x.__class__ = 5",
        "del x.__class__",
        "del x.field",
        "x.field = other.field = 1",
    ):
        yield control_source(f"class C:\n    pass\nx = C()\n{statement}"), "#guard !(compile pythonSource).isOk"


def initializer_controls(placements):
    source = control_source("""
        captured = 4
        class Parent:
            captured = 50
            before = captured
            def __init__(receiver, value, ignored):
                receiver.value = value
                receiver.from_outer = captured
            after = before
        class Child(Parent):
            def ordinary(self):
                return 91
        captured = 7
        factory = Child
        made = factory(12, object())
        ___assertEqual(made.value, 12)
        ___assertEqual(made.from_outer, 7)
        """)
    for helpers, preamble in placements:
        construction = []
        outcome, scope, bodies, calls, count, reached = run_python(source, helpers, preamble,
                                                                 construction=construction)
        assert outcome is None and count == 1 and scope["tail"] == 9 and calls == [(12, 12), (7, 7)]
        parent = bodies[0][1]
        assert (parent["captured"], parent["before"], parent["after"]) == (50, 50, 50)
        made = reached[0]["made"]
        assert type(made) is reached[0]["Child"] and made.__dict__ == {"value": 12, "from_outer": 7}
        assert [event[0] for event in construction] == ["object", "construct", "call", "return"]
        assert construction[1] == ("construct", "Child")
        assert construction[2][1]["receiver"] is made and construction[2][1]["value"] == 12
        assert type(construction[2][1]["ignored"]) is object and construction[2][1]["captured"] == 7
        assert construction[3][2] is None
    yield source, f"""#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  7 [(2, "Parent", none, [("captured", .int 50), ("before", .int 50), ("after", .int 50)]),
     (3, "Child", some 2, [])]
  [(1, .int 7), (4, .stockObject ⟨4⟩), (5, .linkedInstanceData ⟨⟨5⟩, ⟨3⟩⟩ (some ⟨6⟩)),
   (6, .dictionaryData {dictionary_entries({"value": 12, "from_outer": 7})})]
  [] [] (some [some (.ok .none)])"""

    source = control_source("""
        class Saved:
            field = 4
            def field(self):
                return 0
            field = 9
        made = Saved()
        ___assertEqual(made.field, 9)
        """)
    for helpers, preamble in placements:
        construction = []
        outcome, _, bodies, calls, _, _ = run_python(source, helpers, preamble, construction=construction)
        assert outcome is None and calls == [(9, 9)] and bodies[0][1]["field"] == 9
        assert construction == [("construct", "Saved")]
    yield source, """#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  4 [(1, "Saved", none, [("field", .int 9)])] [(3, .dictionaryData [])] [] [] (some [])"""

    for tail, py_kind, py_message, error, observation, events in (
        ("return 5", "TypeError", "__init__() should return None, not 'int'",
         '(Core.Closure.Class.typeError "__init__() should return None, not \'int\'")',
         ".raised (.runtime ERROR)", "[some (.ok (.int 5))]"),
        ("return receiver", "TypeError", "__init__() should return None, not 'C'",
         '(Core.Closure.Class.typeError "__init__() should return None, not \'C\'")',
         ".raised (.runtime ERROR)", "[some (.ok (.linkedInstance ⟨⟨4⟩, ⟨3⟩⟩))]"),
        ("return absent", "NameError", "name 'absent' is not defined",
         '(.nameError "absent")', ".raised (.runtime ERROR)", "[some (.error ERROR)]"),
        ("assert False", "AssertionError", "",
         ".assertionError", ".raised (.assertionError .empty)", "[some (.error ERROR)]"),
    ):
        source = control_source(f"""
            result = 17
            def keep():
                return result
            class C:
                def __init__(receiver, value):
                    receiver.saved = value
                    {tail}
            result = C(6)
            """)
        for helpers, preamble in placements:
            construction = []
            outcome, scope, _, calls, count, reached = run_python(source, helpers, preamble,
                                                                  construction=construction)
            assert outcome == (py_kind, py_message) and "tail" not in scope and not calls and count == 0
            assert reached[0]["result"] == 17
            enters = [event for event in construction if event[0] == "call"]
            assert len(enters) == 1
            receiver = enters[0][1]["receiver"]
            assert receiver.__dict__ == {"saved": 6}
            if py_kind == "TypeError":
                assert construction[-1][0] == "return"
                assert construction[-1][2] == (5 if tail == "return 5" else receiver)
            else:
                assert [event[0] for event in construction] == ["construct", "call", "exception", "return"]
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true (.raised {error})
  (.error ({observation.replace('ERROR', error)})) 6 [(3, "C", none, [])]
  [(1, .int 17), (2, .closureTupleData [⟨1⟩]), (4, .linkedInstanceData ⟨⟨4⟩, ⟨3⟩⟩ (some ⟨5⟩)),
   (5, .dictionaryData {dictionary_entries({"saved": 6})})]
  [] [] (some {events.replace('ERROR', error)})"""

    for call, expected, error, trace, frontier, cells in (
        ("missingCtor(object())", ("NameError", "name 'missingCtor' is not defined"),
         '(.nameError "missingCtor")', [], 2, "[]"),
        ("C(object(), missingArg)", ("NameError", "name 'missingArg' is not defined"),
         '(.nameError "missingArg")', ["object"], 3, "[(2, .stockObject ⟨2⟩)]"),
        ("C(object())", ("TypeError", "exercise.<locals>.C.__init__() missing 1 required positional argument: 'second'"),
         "(.positionalArity 3 2)", ["object", "construct"], 5,
         "[(2, .stockObject ⟨2⟩), (3, .linkedInstanceData ⟨⟨3⟩, ⟨1⟩⟩ (some ⟨4⟩)), (4, .dictionaryData [])]"),
    ):
        source = control_source(f"""
            class C:
                def __init__(receiver, first, second):
                    def kept():
                        return first
            {call}
            """)
        for helpers, preamble in placements:
            construction = []
            outcome, scope, _, calls, count, _ = run_python(source, helpers, preamble, construction=construction)
            assert (outcome, [event[0] for event in construction]) == (expected, trace), (call, outcome, construction)
            assert "tail" not in scope and not calls and count == trace.count("object")
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true (.raised {error})
  (.error (.raised (.runtime {error}))) {frontier} [(1, "C", none, [])] {cells}
  [] [] (some [])"""

    # A CPython-only observer sees the default allocation even when argument
    # binding rejects before the first initializer instruction.
    observed = []

    class BindingProbe:
        def __init__(self, argument):
            observed.append("body")

        def __del__(self):
            observed.append(("allocated", type(self).__name__, self.__dict__))

    try:
        BindingProbe()
    except TypeError:
        observed.append("bind rejected")
    assert observed == [("allocated", "BindingProbe", {}), "bind rejected"]

    for body in (
        "class C:\n    def __init__(self, arg=4):\n        pass",
        "class C:\n    def __new__(self):\n        pass",
        "class C:\n    def __init__(self):\n        return __class__",
        "class C:\n    def first(self):\n        pass\n    def second(self):\n        pass",
    ):
        yield control_source(body), "#guard !(compile pythonSource).isOk"


def dictionary_reset_controls(placements):
    source = control_source("""
        class C:
            inherited = 40
        x = C()
        alias = x
        x.stale = 1
        old = x.__dict__
        carrier = C()
        carrier.new = 2
        replacement = carrier.__dict__
        x.__dict__ = replacement
        ___assertFalse(hasattr(alias, "stale"))
        ___assertEqual(alias.new, 2)
        old["stale"] = 9
        replacement["new"] = 6
        replacement["inherited"] = 8
        ___assertEqual(x.new, 6)
        ___assertEqual(x.inherited, 8)
        alias.from_x = 8
        ___assertEqual(carrier.from_x, 8)
        del x.__dict__
        del alias.__dict__
        replacement["new"] = 11
        ___assertEqual(carrier.new, 11)
        ___assertFalse(hasattr(alias, "new"))
        ___assertEqual(alias.inherited, 40)
        fresh = alias.__dict__
        alias.__dict__ = alias.__dict__
        alias.stale = 12
        ___assertEqual(fresh, {"stale": 12})
        ___assertEqual(old, {"stale": 9})
        ___assertEqual(carrier.__dict__, {"new": 11, "inherited": 8, "from_x": 8})
        """)
    previous = dictionary_entries({"stale": 9})
    replacement = dictionary_entries({"new": 11, "inherited": 8, "from_x": 8})
    fresh = dictionary_entries({"stale": 12})
    for helpers, preamble in placements:
        outcome, scope, _, _, count, reached = run_python(source, helpers, preamble)
        assert outcome is None and count == 0 and scope["tail"] == 9
        local = reached[0]
        assert local["alias"] is local["x"]
        assert local["fresh"] is local["x"].__dict__
        assert local["replacement"] is local["carrier"].__dict__
        assert local["old"] is not local["fresh"] and local["old"] is not local["replacement"]
        assert local["replacement"] is not local["fresh"]
        assert list(local["replacement"].items()) == [("new", 11), ("inherited", 8), ("from_x", 8)]
    yield source, f"""#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  10 [(1, "C", none, [("inherited", .int 40)])]
  [(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ (some ⟨6⟩)), (3, .dictionaryData {previous}),
   (4, .linkedInstanceData ⟨⟨4⟩, ⟨1⟩⟩ (some ⟨5⟩)), (5, .dictionaryData {replacement}),
   (6, .dictionaryData {fresh}), (7, .dictionaryData {fresh}),
   (8, .dictionaryData {previous}), (9, .dictionaryData {replacement})] [] [] (some [])"""

    for follow, dictionary, frontier in (
        ("___assertFalse(hasattr(x, 'saved'))", "none", 4),
        ("___assertTrue(hasattr(x, '__class__'))", "none", 4),
        ("___assertTrue(hasattr(x, '__dict__'))\ncache = x.__dict__", "(some ⟨4⟩)", 5),
        ("hasattr(x, '__dict__')\ncache = x.__dict__", "(some ⟨4⟩)", 5),
        ("x.saved = 13\ncache = x.__dict__", "(some ⟨4⟩)", 5),
    ):
        source = control_source("class C:\n    pass\nx = C()\nx.saved = 7\nold = x.__dict__\n"
                                "del x.__dict__\ndel x.__dict__\n" + follow)
        expected = {"saved": 13} if "x.saved = 13" in follow else {}
        for helpers, preamble in placements:
            outcome, scope, _, _, count, reached = run_python(source, helpers, preamble)
            assert outcome is None and count == 0 and scope["tail"] == 9
            local = reached[0]
            assert local["old"] == {"saved": 7} and local["x"].__dict__ == expected
            if "cache" in local:
                assert local["cache"] is local["x"].__dict__ and local["cache"] is not local["old"]
        tail = f", (4, .dictionaryData {dictionary_entries(expected)})" if frontier == 5 else ""
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  {frontier} [(1, "C", none, [])] [(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ {dictionary}),
   (3, .dictionaryData {dictionary_entries({"saved": 7})}){tail}] [] [] (some [])"""

    cases = (
        ("x.__dict__ = object()", "TypeError", "__dict__ must be set to a dictionary, not a 'object'",
         ["object"], "[(4, .stockObject ⟨4⟩)]", 5),
        ("x.__dict__ = None", "TypeError", "__dict__ must be set to a dictionary, not a 'NoneType'",
         [], "[]", 4),
        ("C().__dict__ = object()", "TypeError", "__dict__ must be set to a dictionary, not a 'object'",
         ["object", "construct"], "[(4, .stockObject ⟨4⟩), (5, .linkedInstanceData ⟨⟨5⟩, ⟨1⟩⟩ (some ⟨6⟩)), (6, .dictionaryData [])]", 7),
        ("missing.__dict__ = object()", "NameError", "name 'missing' is not defined",
         ["object"], "[(4, .stockObject ⟨4⟩)]", 5),
        ("object().__dict__ = missing", "NameError", "name 'missing' is not defined",
         [], "[]", 4),
        ("object().__dict__ = {}", "AttributeError",
         "'object' object has no attribute '__dict__' and no __dict__ for setting new attributes",
         ["object"], "[(4, .dictionaryData []), (5, .stockObject ⟨5⟩)]", 6),
        ("object().__dict__ = object()", "AttributeError",
         "'object' object has no attribute '__dict__' and no __dict__ for setting new attributes",
         ["object", "object"], "[(4, .stockObject ⟨4⟩), (5, .stockObject ⟨5⟩)]", 6),
        ("del object().__dict__", "AttributeError",
         "'object' object has no attribute '__dict__' and no __dict__ for setting new attributes",
         ["object"], "[(4, .stockObject ⟨4⟩)]", 5),
        ("(7).__dict__ = object()", "AttributeError",
         "'int' object has no attribute '__dict__' and no __dict__ for setting new attributes",
         ["object"], "[(4, .stockObject ⟨4⟩)]", 5),
        ("C.__dict__ = object()", "AttributeError", "attribute '__dict__' of 'type' objects is not writable",
         ["object"], "[(4, .stockObject ⟨4⟩)]", 5),
        ("del C.__dict__", "AttributeError", "attribute '__dict__' of 'type' objects is not writable",
         [], "[]", 4),
        ("object.__dict__ = {}", "TypeError", "cannot set '__dict__' attribute of immutable type 'object'",
         [], "[(4, .dictionaryData [])]", 5),
        ("del type.__dict__", "TypeError", "cannot set '__dict__' attribute of immutable type 'type'",
         [], "[]", 4),
        ("missing.__dict__ = x.__dict__", "NameError", "name 'missing' is not defined",
         [], "[]", 5),
    )
    for statement, kind, message, trace, extra, frontier in cases:
        reset = statement.endswith("= x.__dict__")
        prelude = "class C:\n    pass\nx = C()\nx.saved = 7\nold = x.__dict__\n"
        source = control_source(prelude + ("del x.__dict__\n" if reset else "") + statement)
        for helpers, preamble in placements:
            construction = []
            outcome, scope, _, calls, _, reached = run_python(source, helpers, preamble, construction=construction)
            assert outcome == (kind, message) and "tail" not in scope and not calls
            assert [event[0] for event in construction] == ["construct"] + trace
            local = reached[0]
            assert local["old"] == {"saved": 7}
            assert local["x"].__dict__ == ({} if reset else {"saved": 7})
        if kind == "NameError":
            error = '.nameError "missing"'
        else:
            cls = "typeError" if kind == "TypeError" else "attributeError"
            error = f".raisedInstance (.message .{cls} (Core.Text.ofString {json.dumps(message)}))"
        pointer = "(some ⟨4⟩)" if reset else "(some ⟨3⟩)"
        if reset:
            extra = "[(4, .dictionaryData [])]"
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true (.raised ({error}))
  (.error (.raised (.runtime ({error})))) {frontier} [(1, "C", none, [])]
  ([(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ {pointer}),
    (3, .dictionaryData {dictionary_entries({"saved": 7})})] ++ {extra}) [] [] (some [])"""

    for body in (
        "class C:\n    __dict__ = {}",
        "class C:\n    def __dict__(self):\n        pass",
        "class C:\n    def __setattr__(self, key, value):\n        pass",
        "class C:\n    def __delattr__(self, key):\n        pass",
    ):
        yield control_source(body), "#guard !(compile pythonSource).isOk"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    builtin, preamble = STOCK["PRIOR"]["pinned_helpers"](args.upstream, ("___assertTrue", "___assertFalse"))
    placements = ((builtin, False), (preamble, True))
    cases = list(controls(placements))
    mutations = list(mutation_controls(placements))
    initializers = list(initializer_controls(placements))
    resets = list(dictionary_reset_controls(placements))
    fixtures = list(pin_cases(args.upstream, placements)) + cases + mutations + initializers + resets
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), fixtures, LEAN,
                                            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "class_controls": len(cases), "mutation_controls": len(mutations),
                      "initializer_controls": len(initializers), "dictionary_reset_controls": len(resets),
                      "full_pin_admitted": True,
                      "full_pin_completed": True, "full_pin_completed_cpython": True,
                      "fixed_profiles_full_pin_error": "NameError: object"}))


if __name__ == "__main__":
    main()

# SPDX-License-Identifier: MIT
"""Check the linked class namespace, base preparation and stock instance dictionary."""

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

private def classRun (source : Source.Module) (entry builder : String) (moduleName : Bool)
    (expected : Completion) (outcome : Result) (frontier : Nat) (classes : List ClassView)
    (cells : List (Nat × Value) := []) (earlier : List (String × Result) := [])
    (globals : Bindings := []) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := classSpace placement builder moduleName globals
    let (_, state) := runPrefix compiled.table 512
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished ordinary completion := state | return false
    let seeded := Seeded.run space compiled startingHeap
    return completion == expected &&
      seeded.completion == (outcome.map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall) &&
      ordinary.heap.next == frontier && seeded.heap.next == frontier &&
      heapView ordinary.heap == heapView seeded.heap &&
      classView seeded.heap == classes &&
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


def run_python(source, helpers, preamble, *, builder="stock", module_name=True, globals=None):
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

    saved = sys.gettrace()
    sys.monitoring.use_tool_id(4, "linked class operands")
    sys.monitoring.register_callback(4, sys.monitoring.events.CALL, count)
    sys.monitoring.set_events(4, sys.monitoring.events.CALL)
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), scope)
    except (NameError, TypeError, AssertionError) as error:
        outcome = (type(error).__name__, str(error))
    else:
        outcome = None
    finally:
        sys.settrace(saved)
        sys.monitoring.set_events(4, 0)
        sys.monitoring.register_callback(4, sys.monitoring.events.CALL, None)
        sys.monitoring.free_tool_id(4)
    return outcome, scope, class_bodies, receipts, len(allocations), reached


def pin_cases(upstream, placements):
    raw = STOCK["SUITE"]["pinned_source"](upstream, PIN, SHA)
    lines = raw.splitlines(keepends=True)
    for end, frontier, cells in (
        (20, 5, "[]"),
        (21, 7, '[(5, .linkedInstance ⟨⟨5⟩, ⟨4⟩, ⟨6⟩⟩), (6, .dictionaryData [])]'),
        (22, 8, '[(5, .linkedInstance ⟨⟨5⟩, ⟨4⟩, ⟨6⟩⟩), (6, .dictionaryData []), (7, .dictionaryData [])]'),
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
    yield source, """#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""
    for rejected in ("".join(lines[:23]) + "\n" + lines[-1], raw):
        yield rejected, """#guard match compile pythonSource with
  | .error (.source (.functionBody .bodyShape)) => true
  | _ => false"""
    for helpers, preamble in placements:
        outcome, _, _, calls, _, _ = run_python(raw, helpers, preamble)
        assert outcome is None and len(calls) == 12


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
  9 [(3, "C", none, [("first", .int 11), ("shadow", .int 6), ("captured", .int 7),
    ("saved", .int 5), ("last", .int 6)]), (6, "Child", some 3, [])]
  [(4, .linkedInstance ⟨⟨4⟩, ⟨3⟩, ⟨5⟩⟩), (7, .linkedInstance ⟨⟨7⟩, ⟨6⟩, ⟨8⟩⟩)]"""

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
        cells = '[(1, .int 9), (2, .stockObject ⟨2⟩)]' if allocations else '[(1, .int 9)]'
        yield source, f"""#guard classRun pythonSource "exercise" "{builder}" {str(name).lower()}
  (.raised ({error})) (.error (.raised (.runtime ({error})))) {2 + allocations} [] {cells} []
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
        "class C:\n    def method(self):\n        pass",
        "class C:\n    __slots__ = ()",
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
    fixtures = list(pin_cases(args.upstream, placements)) + cases
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), fixtures, LEAN,
                                            extra_imports=STOCK["IMPORTS"])
    print(json.dumps({"cpython": "3.13.5", "controls": len(cases), "matched_pin_prefix": 22,
                      "first_rejected_statement": 23, "full_pin_admitted": False,
                      "full_pin_completed_cpython": True, "fixed_profiles_prefix_error": "NameError: object"}))


if __name__ == "__main__":
    main()

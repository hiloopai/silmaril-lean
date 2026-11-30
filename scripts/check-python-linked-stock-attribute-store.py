# SPDX-License-Identifier: MIT
"""Check stock attribute-store rejection and lazy linked assertion messages."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


ATTR = runpy.run_path(str(Path(__file__).with_name("check-python-linked-stock-hasattr.py")))
TRY = runpy.run_path(str(Path(__file__).with_name("check-python-linked-try.py")))
STOCK = ATTR["STOCK"]
LEAN = ATTR["LEAN"] + TRY["TRY_LEAN"] + """
#guard Core.Closure.Value.rejectStockAttributeStore startingHeap "foo" (.stockObject ⟨0⟩) ==
  .unsupportedStockAttributeStore
"""


def attribute_message(name):
    return f"'object' object has no attribute '{name}' and no __dict__ for setting new attributes"


def pin_cases(upstream):
    basis, preamble = STOCK["PRIOR"]["pinned_helpers"](upstream, ("___assertTrue", "___assertFalse"))
    placements = ((basis, False), (preamble, True))
    raw = STOCK["SUITE"]["pinned_source"](upstream,
        "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py",
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    lines = raw.splitlines(keepends=True)
    classes = {"AttributeError": AttributeError, "TypeError": TypeError}
    for end in (9, 16):
        source = "".join(lines[:end]) + "\n" + lines[-1]
        for helpers, placement in placements:
            status, _, calls = ATTR["EQUALITY"]["execute"](source, helpers, placement, supply_type=True,
                extra_builtins={"hasattr": hasattr, **classes})
            assert status is None and calls == [(object, object), (object, object), (True,), (False,)]

            reached = []

            def trace(frame, event, arg):
                if frame.f_code.co_filename == "<stock attribute block>" and frame.f_code.co_name == "test_object_class":
                    if event == "exception":
                        kind, error, _ = arg
                        assert error.args == (attribute_message("foo"),)
                        assert error.name == "foo" and error.obj is frame.f_locals["a"]
                        reached.append((frame.f_lineno, kind))
                    elif event == "line" and frame.f_lineno in (14, 16):
                        reached.append(frame.f_lineno)
                return trace

            builtins = {"object": object, "type": type, "hasattr": hasattr, **classes}
            namespace = {"__builtins__": builtins}
            (namespace if placement else builtins).update(helpers)
            saved_trace = sys.gettrace()
            sys.settrace(trace)
            try:
                exec(compile(source, "<stock attribute block>", "exec", dont_inherit=True, optimize=0), namespace)
            finally:
                sys.settrace(saved_trace)
            assert reached == ([] if end == 9 else [(12, AttributeError), 14])

        yield source, """#guard attrRun pythonSource "test_object_class" true true .normal (.ok ())
  [] [("test_object_class", .ok .none)]
  [("AttributeError", .exceptionClass .attributeError), ("TypeError", .exceptionClass .typeError)]"""

    for helpers, placement in placements:
        status, _, calls = ATTR["EQUALITY"]["execute"](source, helpers, placement, supply_type=True,
            extra_builtins={"hasattr": hasattr})
        assert status == ("name", "AttributeError")
        assert calls == [(object, object), (object, object), (True,), (False,)]
    yield source, """#guard attrRun pythonSource "test_object_class" true true (.raised (.nameError "AttributeError"))
  (.error (.raised (.runtime (.nameError "AttributeError"))))
  [] [("test_object_class", .error (.raised (.runtime (.nameError "AttributeError"))))]
#guard stockRun pythonSource false (.raised (.nameError "object"))
  (.error (.raised (.runtime (.nameError "object")))) 0 []
  [("test_object_class", .error (.raised (.runtime (.nameError "object"))))]"""
    next_prefix = "".join(lines[:17]) + "\n" + lines[-1]
    for helpers, placement in placements:
        status, _, calls = ATTR["EQUALITY"]["execute"](next_prefix, helpers, placement, supply_type=True,
            extra_builtins={"hasattr": hasattr, **classes})
        assert status is None and calls == [(object, object), (object, object), (True,), (False,), (False,)]
    yield next_prefix, """#guard match compile pythonSource with
  | .error (.functionBody (.bodyProfile _)) => true
  | _ => false"""
    yield raw, "#guard !(compile pythonSource).isOk"


def controls():
    cases = [
        ("""
        a = prior
        try:
            marker = 7
            a.foo = 12
            marker = 90
        except (AttributeError, TypeError):
            assert marker == 7
            marker = 8
        else:
            assert False, "the store unexpectedly returned"
        """, 8, None, None),
        ("""
        a = prior
        try:
            marker = 7
            a.雪 = "unused"
        except AttributeError:
            marker = 8
            raise
        """, 8, ("attribute", (attribute_message("雪"),)),
         f".raisedInstance (.message .attributeError (Core.Text.ofString {json.dumps(attribute_message('雪'), ensure_ascii=False)}))"),
        ("""
        try:
            marker = 7
            missing_target.foo = missing_rhs
        except AttributeError:
            marker = 90
        """, 7, ("name", "missing_rhs"), '.nameError "missing_rhs"'),
        ("""
        try:
            marker = 7
            missing_target.foo = 12
        except AttributeError:
            marker = 90
        """, 7, ("name", "missing_target"), '.nameError "missing_target"'),
        ("""
        try:
            marker = 7
        except MissingFilter:
            marker = 90
        else:
            assert marker == 7, missing_message
            marker = 8
        """, 8, None, None),
        ("""
        try:
            marker = 7
        except AssertionError:
            marker = 90
        else:
            marker = 8
            assert False, "failure 雪"
        """, 8, ("assert", ("failure 雪",)),
         '.raisedInstance (.message .assertionError (Core.Text.ofString "failure 雪"))'),
        ("""
        try:
            marker = 7
        except NameError:
            marker = 90
        else:
            marker = 8
            assert False, missing_message
        """, 8, ("name", "missing_message"), '.nameError "missing_message"'),
        ("""
        try:
            marker = 7
            assert missing_test, missing_message
        except AttributeError:
            marker = 90
        """, 7, ("name", "missing_test"), '.nameError "missing_test"'),
        ("""
        try:
            marker = 7
            assert False, "caught"
        except AssertionError:
            marker = 8
            raise
        """, 8, ("assert", ("caught",)),
         '.raisedInstance (.message .assertionError (Core.Text.ofString "caught"))'),
    ]
    for suite, marker, expected, error in cases:
        source = TRY["fixture"](suite)
        for placement in (False, True):
            assert TRY["execute"](source, placement) == (expected, marker), suite
        if error is None:
            ordinary, seeded, receipt = ".normal", ".ok ()", "some (.ok .none)"
        else:
            ordinary = f".raised ({error})"
            call = f".error (.raised (.runtime ({error})))"
            seeded = f"({call} : Result).map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall"
            receipt = f"some ({call})"
        yield source, f'#guard linkedTry pythonSource {marker} ({ordinary}) ({seeded}) ({receipt})'

    faults = [
        ("""
        a = prior
        a = 7
        try:
            marker = 7
            a.foo = 12
        except AttributeError:
            marker = 8
        """, (None, 8), "unsupportedStockAttributeStore"),
        ("""
        a = prior
        try:
            marker = 7
            a.__class__ = 12
        except TypeError:
            marker = 8
        """, (None, 8), "unsupportedStockAttributeStore"),
        ("""
        try:
            marker = 7
            assert False, 7
        except AssertionError:
            marker = 8
        """, (None, 8), "unsupportedAssertionMessage"),
    ]
    for suite, expected, fault in faults:
        source = TRY["fixture"](suite)
        for placement in (False, True):
            assert TRY["execute"](source, placement) == expected
        yield source, f"""#guard linkedTry pythonSource 7 (.executorFault .{fault})
  (.error (.directCallFault .{fault})) none"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    focused = list(controls())
    cases = list(pin_cases(args.upstream)) + focused
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), cases, LEAN,
                                            extra_imports=STOCK["IMPORTS"])
    print(json.dumps({"cpython": "3.13.5", "controls": len(focused), "matched_pin_prefix": 16,
                      "first_rejected_prefix": 17, "full_pin_admitted": False}))

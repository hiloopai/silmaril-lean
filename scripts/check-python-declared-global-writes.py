# SPDX-License-Identifier: MIT
"""Compare checked declared-global writes with CPython 3.13.5."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

INDEX = runpy.run_path(str(Path(__file__).with_name("check-python-sequence-index.py")))
STOCK = INDEX["STOCK"]
Case = INDEX["Case"]
PINS = {
    "k-python/programs/testfuncfinally1.py": "0ad4db0e5ff01b6c818a954a9f5f3704aac23384c8e55ac3d5f44030c35174d9",
    "lambda-py/python-reference/scope/nesting-plus-free-ref-to-global.py": "8e1cf12e22354b52c6b6202536666e111a81e2cb90c72f279f1f132013a62279",
    "lambda-py/python-reference/dict/dict-keys-effects.py": "d1ecb44bae2c4f89e54ee406a9740b8e3ed37edfb47e2aecc5b33d09d2f56eb9",
}

LEAN = INDEX["LEAN"].replace(
    "heapView reached == heapView projected.project",
    "heapView reached == heapView projected.project && reached.globalWrites.map viewWrite == projected.globalWrites.map viewWrite",
)
LEAN = LEAN.replace(
    "private def projectInvocation",
    """private def viewWrite (entry : String × Core.Closure.Value) : String × Value :=
  (entry.1, Seeded.seededValue entry.2)

private def projectInvocation""",
) + """
private def emptySpace (_ : Seeded.SeedPlacement) : Namespace := .empty

private def shadowSpace (_ : Seeded.SeedPlacement) : Namespace := ⟨[], [("x", .int 3)]⟩

"""


def cases(pins):
    yield Case("unchanged caller finally observes the function's write", pins["k-python/programs/testfuncfinally1.py"], """
#guard verifyIndex pythonSource none 1 [] [("x", .int 8)] [] true emptySpace 1
#guard verifyIndex pythonSource none 1 [] [("x", .int 8)] [] true Seeded.legacySeed 1
""", {"x": 8})

    yield Case("unchanged closure factory", pins["lambda-py/python-reference/scope/nesting-plus-free-ref-to-global.py"], """
#guard verifyIndex pythonSource none 4 [] [("global_nest_x", .int 10)] [] true Seeded.legacySeed 6
#guard verifyIndex pythonSource (some (.nameError "___assertEqual")) 3 []
  [("global_nest_x", .int 10)] [] true emptySpace 2
""", {"global_nest_x": 10})

    raw = pins["lambda-py/python-reference/dict/dict-keys-effects.py"]
    yield Case("dictionary key functions before the computed display", "".join(raw.splitlines(keepends=True)[:10]) + """
f()
g()
assert x == 4 and y == 5
""", """
#guard verifyIndex pythonSource none 2 [] [("x", .int 4), ("y", .int 5)] [] true emptySpace 2
""", {"x": 4, "y": 5})

    yield Case("unchanged dictionary effects with computed keys and live view equality", raw, """
private def key1 := Core.Text.ofString "key1"
private def key2 := Core.Text.ofString "key2"
private def display : List Core.Module.Dictionary.Entry :=
  [(.text key1, .text (Core.Text.ofString "fval")), (.text key2, .text (Core.Text.ofString "gval"))]
private def reachedBindings : Bindings := [("x", .int 4), ("y", .int 5), ("o", .dictionary ⟨0⟩)]
#guard verifyIndex pythonSource none 4
  [.dictionaryData display, .dictionaryViewData .keys ⟨0⟩, .stockSetData [.atom (.text key1), .atom (.text key2)]]
  reachedBindings [] true Seeded.legacySeed 6
#guard verifyIndex pythonSource (some (.nameError "___assertEqual")) 2 [.dictionaryData display]
  reachedBindings [] true emptySpace 2
""", {"x": 4, "y": 5, "o": {"key1": "fval", "key2": "gval"}})

    yield Case("computed keys and values run in source order and keep the first equal key", """\
trace = 0
def key():
    global trace
    trace = trace + 1
    return 1
def value():
    global trace
    assert trace == 1
    trace = trace + 2
    return 11
def last():
    global trace
    assert trace == 3
    trace = trace + 4
    return 99
d = {key(): value(), 8: 80, True: last()}
""", """
private def orderedEntries : List Core.Module.Dictionary.Entry :=
  [(.scalar (.int 1), .scalar (.int 99)), (.scalar (.int 8), .scalar (.int 80))]
#guard verifyIndex pythonSource none 1 [.dictionaryData orderedEntries]
  [("trace", .int 7), ("d", .dictionary ⟨0⟩)] [] true emptySpace 3
""", {"trace": 7, "d": {1: 99, 8: 80}})

    yield Case("later key exception retains writes and skips its value and publication", """\
trace = 0
d = 41
def first():
    global trace
    trace = 1
    return 1
def fail():
    global trace
    trace = 2
    return missing
def skipped():
    global trace
    trace = 9
    return 2
d = {first(): 1, fail(): skipped()}
late = 5
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 []
  [("trace", .int 2), ("d", .int 41)] ["late"] true emptySpace 2
""", {"trace": 2, "d": 41}, (NameError, "name 'missing' is not defined"), ("late",))

    yield Case("construction checks hashability after every expression has run", """\
key = {}
trace = 0
def last():
    global trace
    trace = 2
    return 99
d = {key: 1, 2: last()}
late = 5
""", """
private def hashError : RuntimeError :=
  .raisedInstance (.message .typeError (Core.Text.ofString "unhashable type: 'dict'"))
#guard verifyIndex pythonSource (some hashError) 1 [.dictionaryData []]
  [("trace", .int 2), ("key", .dictionary ⟨0⟩)] ["d", "late"] true emptySpace 1
""", {"trace": 2, "key": {}}, (TypeError, "unhashable type: 'dict'"), ("d", "late"))

    entries = ", ".join(f"key(): {n}" for n in range(1, 16))
    yield Case("fifteen computed pairs use one checked construction",
               f"def key():\n    return 1\nd = {{{entries}}}\n", """
#guard verifyIndex pythonSource none 1 [.dictionaryData [(.scalar (.int 1), .scalar (.int 15))]]
  [("d", .dictionary ⟨0⟩)] [] true emptySpace 15
""", {"d": {1: 15}})

    entries = ", ".join(f"key(): {n}" for n in range(1, 17))
    yield Case("sixteen computed pairs exceed the single-build profile",
               f"def key():\n    return 1\nd = {{{entries}}}\n", """
#guard match compile pythonSource with
  | .error (.source (.scalar .expressionProfile)) => true
  | _ => false
""", {"d": {1: 16}})

    for added in (2, 3):
        source = f"""\
d = {{1: 10}}
saved = d.keys()
alias = d
rhs = {{1}} | {{2}}
d = {{9: 90}}
def change():
    global entered
    alias[{added}] = 20
    entered = 1
    return rhs
___assertEqual(saved, change())
___assertEqual(rhs, saved)
late = 5
"""
        if added == 2:
            yield Case("comparison reads the saved view after the right operand mutates it", source, """
#guard verifyIndex pythonSource none 4 []
  [("entered", .int 1), ("late", .int 5), ("saved", .dictionaryView ⟨1⟩), ("rhs", .stockSet ⟨4⟩), ("alias", .dictionary ⟨0⟩), ("d", .dictionary ⟨5⟩)]
  [] false Seeded.legacySeed 4
""", {"d": {9: 90}, "alias": {1: 10, 2: 20}, "entered": 1, "late": 5})
        else:
            yield Case("comparison failure retains the live view and right operand's writes", source, """
private def mismatch : RuntimeError := .raisedInstance (.assertionSetPair ⟨1⟩ ⟨4⟩)
#guard verifyIndex pythonSource (some mismatch) 3 []
  [("entered", .int 1), ("saved", .dictionaryView ⟨1⟩), ("rhs", .stockSet ⟨4⟩), ("alias", .dictionary ⟨0⟩), ("d", .dictionary ⟨5⟩)]
  ["late"] false Seeded.legacySeed 3
""", {"d": {9: 90}, "alias": {1: 10, 3: 20}, "entered": 1}, (AssertionError, None), ("late",))

    yield Case("module writes shadow builtin fallback and see later module rebinding", """\
def f():
    global x
    x = x + 2
    return x

f()
assert x == 5
x = 12
assert f() == 14
assert x == 14
""", """
#guard verifyIndex pythonSource none 2 [] [("x", .int 14)] [] true shadowSpace 2
""", {"x": 14})

    yield Case("a global write publishes the same live dictionary handle", """\
a = {1: 2}
def f():
    global d
    d = a

f()
d[1] = 3
assert a == {1: 3}
""", """
private def entries : List Core.Module.Dictionary.Entry := [(.scalar (.int 1), .scalar (.int 3))]
#guard verifyIndex pythonSource none 3 [.dictionaryData entries, .dictionaryData entries]
  [("a", .dictionary ⟨0⟩), ("d", .dictionary ⟨0⟩)] [] true emptySpace 1
""", {"a": {1: 3}, "d": {1: 3}})

    yield Case("nested calls see the reached module binding in call order", """\
x = 1
def g():
    global x
    x = x + 1
def f():
    global x
    x = x + 2
    g()
    x = x + 4

f()
assert x == 8
""", """
#guard verifyIndex pythonSource none 1 [] [("x", .int 8)] [] true emptySpace 1
""", {"x": 8})

    yield Case("later outer call arguments see the first argument's write", """\
x = 1
def f():
    global x
    x = x + 1
    return x

___assertEqual(f(), x)
assert x == 2
""", """
#guard verifyIndex pythonSource none 1 [] [("x", .int 2)] [] true Seeded.legacySeed 2
""", {"x": 2})

    yield Case("failed RHS leaves earlier global writes and skips its store", """\
x = 1
def f():
    global x, y
    x = 2
    y = missing
    x = 3

f()
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 []
  [("x", .int 2)] ["y", "late"] true emptySpace 1
""", {"x": 2}, (NameError, "name 'missing' is not defined"), ("y", "late"))

    yield Case("protected caller catches failure after publishing reached globals", """\
x = 0
def f():
    global x
    x = 4
    assert False
try:
    f()
except AssertionError:
    observed = x
""", """
#guard verifyIndex pythonSource none 1 [] [("x", .int 4), ("observed", .int 4)]
  [] true Seeded.legacySeed 1
""", {"x": 4, "observed": 4})


def run_python(case, bindings, placement, error):
    namespace = {"__builtins__": {}}
    target = namespace if placement == "preamble" else namespace["__builtins__"]
    target.update(bindings)
    observed = None
    try:
        exec(compile(case.source, case.label, "exec", dont_inherit=True, optimize=0), namespace)
    except Exception as exc:
        if error == (AssertionError, None):
            observed = type(exc), None
            assert len(exc.args) == 1
            left, right = exc.args[0]
            assert left is namespace["saved"] and right is namespace["rhs"]
        else:
            observed = type(exc), str(exc)
    assert observed == error, (case.label, placement, observed, error)
    for name, value in case.bindings.items():
        actual = namespace[name]
        assert type(actual) is type(value) and actual == value, (case.label, name, actual)
        if isinstance(value, dict):
            assert [(type(key), key, item) for key, item in actual.items()] == [
                (type(key), key, item) for key, item in value.items()
            ], (case.label, name, actual)
    assert all(name not in namespace for name in case.absent)
    if case.label.startswith("a global write"):
        assert namespace["a"] is namespace["d"]
    if case.label.startswith("module writes shadow"):
        assert namespace["__builtins__"]["x"] == 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    root = "tests/python/programs/original"
    pins = {name: STOCK["SUITE"]["pinned_source"](args.upstream, f"{root}/{name}", digest)
            for name, digest in PINS.items()}
    helper = INDEX["SUPPORT"]["helpers"](args.upstream, ("___assertEqual",))
    suite = list(cases(pins))
    for case in suite:
        if "___assertEqual(" in case.source:
            for placement in ("builtin", "preamble"):
                run_python(case, helper, placement, case.error)
            if case.label.startswith(("unchanged closure", "unchanged dictionary")):
                run_python(case, {}, "empty", (NameError, "name '___assertEqual' is not defined"))
        elif case.label.startswith("module writes shadow"):
            run_python(case, {"x": 3}, "builtin", case.error)
        elif case.label.startswith("protected caller"):
            run_python(case, {"AssertionError": AssertionError}, "builtin", case.error)
        else:
            run_python(case, {}, "empty", case.error)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            fixture, fixture.with_suffix(".lean"), [(case.source, case.lean) for case in suite], LEAN,
            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS,
                      "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

# SPDX-License-Identifier: MIT
"""Compare checked exact dictionary equality and copying with CPython 3.13.5."""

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
PIN = "tests/python/programs/original/k-python/programs/testdicts1.py"
SHA256 = "a2cd1ae610206a0169f3a9d904982efd13264f0e31f7455c4bee41efa0fed558"

LEAN = INDEX["LEAN"] + """
private def supplement (bindings : Bindings) : Seeded.SeedPlacement → Namespace
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def emptySpace (_ : Seeded.SeedPlacement) : Namespace := .empty
private def keys := supplement [("KeyError", .exceptionClass .keyError)]
private def dictionaries := supplement [("dict", .builtin .dict)]
private def fullSpace := supplement [("dict", .builtin .dict), ("KeyError", .exceptionClass .keyError)]

private def textAtom (value : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString value)
private def number (value : Int) : Core.Module.Dictionary.Atom := .scalar (.int value)
private def truthKey : Core.Module.Dictionary.Atom := .scalar (.bool true)
private def dictionary (address : Nat) : Value := .dictionary ⟨address⟩
private def data (entries : List Core.Module.Dictionary.Entry) : Value := .dictionaryData entries
"""


def cases(raw):
    yield Case("unchanged pin with both stock bindings", raw, """
private def original : List Core.Module.Dictionary.Entry :=
  [(textAtom "5", textAtom "6"), (textAtom "6", textAtom "7")]
private def inserted := original ++ [(textAtom "7", textAtom "8")]
private def final := inserted.drop 1
private def beforeCopy := [data final, data original, data inserted, data final]
#guard verifyIndex pythonSource none 11 (beforeCopy ++ [data final, data final, data final])
  [("x", dictionary 0)] [] true fullSpace 5
#guard verifyIndex pythonSource (some (.nameError "KeyError")) 9 beforeCopy
  [("x", dictionary 0)] [] true emptySpace 3
#guard verifyIndex pythonSource (some (.nameError "KeyError")) 9 beforeCopy
  [("x", dictionary 0)] [] true Seeded.legacySeed 3
#guard verifyIndex pythonSource (some (.nameError "dict")) 10 beforeCopy
  [("x", dictionary 0)] [] true keys 4
""", {"x": {"6": "7", "7": "8"}})

    yield Case("equal keys and values survive reordered dictionary equality", """\
d = {True: 0, "tail": None}
d[1] = True
other = {"tail": None, 1: 1}
assert d == other and {"tail": None, 1: 1} == d
""", """
private def first := [(truthKey, truthKey), (textAtom "tail", .scalar .none)]
private def second := [(textAtom "tail", .scalar .none), (number 1, number 1)]
#guard verifyIndex pythonSource none 3 [data first, data second, data second]
  [("d", dictionary 0), ("other", dictionary 1)] [] true emptySpace
""", {"d": {True: True, "tail": None}, "other": {"tail": None, 1: 1}})

    yield Case("copy keeps ordered originals after rebinding and independent writes", """\
x = {True: "initial", "tail": "end"}
alias = x
x[1] = "changed"
make = dict
dict = 0
copy = make(alias)
alias["new"] = "source"
copy["tail"] = "copy"
assert copy == {"tail": "copy", 1: "changed"}
assert x == {"new": "source", "tail": "end", 1: "changed"}
""", """
private def sourceEntries :=
  [(truthKey, textAtom "changed"), (textAtom "tail", textAtom "end"), (textAtom "new", textAtom "source")]
private def copyEntries := [(truthKey, textAtom "changed"), (textAtom "tail", textAtom "copy")]
private def copyDisplay := [(textAtom "tail", textAtom "copy"), (number 1, textAtom "changed")]
private def sourceDisplay :=
  [(textAtom "new", textAtom "source"), (textAtom "tail", textAtom "end"), (number 1, textAtom "changed")]
#guard verifyIndex pythonSource none 6 [data sourceEntries, data copyEntries, data copyDisplay, data sourceDisplay]
  [("x", dictionary 0), ("alias", dictionary 0), ("copy", dictionary 1), ("dict", .int 0),
   ("make", .builtin .dict)] [] true dictionaries 1
""", {"x": {True: "changed", "tail": "end", "new": "source"},
      "copy": {True: "changed", "tail": "copy"}, "dict": 0})

    yield Case("unequal dictionaries raise assertion after two displays", """\
assert {1: 2} == {True: 3}
late = 1
""", """
#guard verifyIndex pythonSource (some .assertionError) 1
  [data [(number 1, number 2)], data [(truthKey, number 3)]] [] ["late"] true emptySpace
""", {}, (AssertionError, ""), ("late",))

    yield Case("left comparison operand stays reached on a failed copy callee lookup", """\
assert {1: 2} == dict(missing)
""", """
#guard verifyIndex pythonSource (some (.nameError "dict")) 1 [data [(number 1, number 2)]]
  [] [] true emptySpace 1
""", {}, (NameError, "name 'dict' is not defined"))

    yield Case("masked callee prepares argument before dispatch and skips the key", """\
x = {1: 2}
dict = 0
assert dict(missing)[unreached] == 2
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [data [(number 1, number 2)]]
  [("x", dictionary 0), ("dict", .int 0)] [] true dictionaries 1
""", {"x": {1: 2}, "dict": 0}, (NameError, "name 'missing' is not defined"))

    yield Case("copy allocation stays reached after a missing index expression", """\
x = {1: 2}
assert dict(x)[missing] == 2
""", """
private def contents := data [(number 1, number 2)]
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [contents, contents]
  [("x", dictionary 0)] [] true dictionaries 1
""", {"x": {1: 2}}, (NameError, "name 'missing' is not defined"))

    yield Case("copy allocation stays reached after a stock missing key", """\
x = {1: 2}
assert dict(x)[5] == 2
""", """
private def contents := data [(number 1, number 2)]
#guard verifyIndex pythonSource (some (.missingDictionaryKey (number 5))) 1 [contents, contents]
  [("x", dictionary 0)] [] true dictionaries 1
""", {"x": {1: 2}}, (KeyError, "5"))

    yield Case("stale handles and non-dictionary arguments allocate nothing", "pass\n", """
private def copyFault (argument : Core.Closure.Value) : Bool :=
  match Core.Closure.Executor.invokeStockDict .ordinary .empty some [argument] with
  | .error .unsupportedDictionaryOperand reached => reached.next == 0
  | _ => false
#guard copyFault (.dictionary ⟨0⟩)
#guard copyFault (.int 1)
""", {})


def run_python(case, bindings, placement, error):
    namespace = {"__builtins__": {}}
    target = namespace if placement == "preamble" else namespace["__builtins__"]
    target.update(bindings)
    observed = None
    try:
        exec(compile(case.source, case.label, "exec", dont_inherit=True, optimize=0), namespace)
    except Exception as exc:
        observed = type(exc), str(exc)
    assert observed == error, (case.label, placement, observed, error)
    for name, expected in case.bindings.items():
        actual = namespace[name]
        assert type(actual) is type(expected) and actual == expected, (case.label, name, actual)
        if type(expected) is dict:
            assert list(actual.items()) == list(expected.items())
            assert [type(key) for key in actual] == [type(key) for key in expected]
    assert all(name not in namespace for name in case.absent)
    if "alias" in namespace:
        assert namespace["alias"] is namespace["x"]
        assert namespace["copy"] is not namespace["x"]


def audit(case):
    if case.label == "unchanged pin with both stock bindings":
        for placement in ("builtin", "preamble"):
            run_python(case, {"dict": dict, "KeyError": KeyError}, placement, None)
            run_python(case, {"KeyError": KeyError}, placement, (NameError, "name 'dict' is not defined"))
        run_python(case, {}, "empty", (NameError, "name 'KeyError' is not defined"))
    elif case.label.startswith(("copy ", "masked callee")):
        for placement in ("builtin", "preamble"):
            run_python(case, {"dict": dict}, placement, case.error)
    else:
        run_python(case, {}, "empty", case.error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    raw = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, SHA256)
    suite = list(cases(raw))
    for case in suite:
        audit(case)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            fixture, fixture.with_suffix(".lean"), [(case.source, case.lean) for case in suite], LEAN,
            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pin": PIN, "sha256": SHA256,
                      "supplements": ["KeyError", "dict"], "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

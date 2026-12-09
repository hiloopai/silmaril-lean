# SPDX-License-Identifier: MIT
"""Compare checked module unpacking and comparison conjunctions with CPython."""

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
    "testassign2.py": "6be116f5f5b3b9dcc43eb309b8125a917d4891b4c4f07861160c1757f2ab7c44",
    "testassign3.py": "a24ce7c5dfab28fc45b9c21eed297b71b119c0bdbe5f0bd458a466372ad40f91",
    "testassign4.py": "2affc69db58a59c4a9e8ec99148f6daa1de9d544166a2e16569ecb2d13cf841d",
    "testdicts1.py": "a2cd1ae610206a0169f3a9d904982efd13264f0e31f7455c4bee41efa0fed558",
}

LEAN = INDEX["LEAN"] + """
private def emptySpace (_ : Seeded.SeedPlacement) : Namespace := .empty

private def keySpace : Seeded.SeedPlacement → Namespace
  | .builtin => ⟨[], [("KeyError", .exceptionClass .keyError)]⟩
  | .preamble => ⟨[("KeyError", .exceptionClass .keyError)], []⟩

private def textAtom (value : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString value)

private def notAdmitted (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source _) => true
  | _ => false
"""


def cases(pins):
    for name, expected in (
        ("testassign2.py", {"x": 6, "y": 5}),
        ("testassign3.py", {"x": 1, "y": 2, "z": 3, "w": 4}),
        ("testassign4.py", {"x": 1, "y": 2, "z": 3, "w": 4}),
    ):
        bindings = "[" + ", ".join(f'("{key}", .int {value})' for key, value in expected.items()) + "]"
        yield Case(name, pins[name], f"""
#guard verifyIndex pythonSource none 0 [] {bindings} [] true emptySpace
#guard verifyIndex pythonSource none 0 [] {bindings} [] true Seeded.legacySeed
""", expected)

    dictionary_lines = pins["testdicts1.py"].splitlines(keepends=True)
    yield Case("testdicts1.py through line 2", "".join(dictionary_lines[:2]), """
private def contents : List Core.Module.Dictionary.Entry :=
  [(textAtom "5", textAtom "6"), (textAtom "6", textAtom "7")]
#guard verifyIndex pythonSource none 2 [.dictionaryData contents] [("x", .dictionary ⟨0⟩)]
  [] true emptySpace 2
""", {"x": {"5": "6", "6": "7"}})
    yield Case("unpack follows target order and preserves scalar tags", """\
x, [x, flag, absent], y = [1, (2, True, None), -3]
assert x == 2 and flag == True and absent == None and y != 0
""", """
#guard verifyIndex pythonSource none 0 [] [("x", .int 2), ("flag", .bool true), ("absent", .none),
  ("y", .int (-3))] [] true emptySpace
""", {"x": 2, "flag": True, "absent": None, "y": -3})

    yield Case("false comparison skips a dictionary write and missing lookup", """\
d = {1: 2}
alias = d
assert d[1] == 3 and alias.clear() == None and d[missing] == 0
late = 1
""", """
#guard verifyIndex pythonSource (some .assertionError) 1 [.dictionaryData [(.scalar (.int 1), .scalar (.int 2))]]
  [("d", .dictionary ⟨0⟩), ("alias", .dictionary ⟨0⟩)] ["late"] true emptySpace 1
""", {"d": {1: 2}, "alias": {1: 2}}, (AssertionError, ""), ("late",))

    yield Case("reached KeyError preserves the earlier dictionary write", """\
d = {1: 2}
alias = d
assert alias.clear() == None and d[1] == 2 and d[missing] == 0
late = 1
""", """
#guard verifyIndex pythonSource (some (.missingDictionaryKey (.scalar (.int 1)))) 2
  [.dictionaryData []] [("d", .dictionary ⟨0⟩), ("alias", .dictionary ⟨0⟩)] ["late"]
  true emptySpace 2
""", {"d": {}, "alias": {}}, (KeyError, "1"), ("late",))

    yield Case("protected conjunction uses stock handler selection", """\
d = {1: 2}
try:
    assert d.clear() == None and d[1] == 2 and d[missing] == 0
except KeyError:
    handled = 1
""", """
#guard verifyIndex pythonSource none 2 [.dictionaryData []] [("d", .dictionary ⟨0⟩), ("handled", .int 1)]
  [] true keySpace 2
""", {"d": {}, "handled": 1})

    yield Case("nested arity mismatch stays outside the checked profile", """\
x, (y, z) = (7, (8,))
""", """
#guard notAdmitted pythonSource
""", {"x": 7}, (ValueError, "not enough values to unpack (expected 2, got 1)"), ("y", "z"))
    yield Case("dynamic RHS effects stay outside the checked profile", """\
d = {1: 2}
x, y = (d.clear(), 1)
""", """
#guard notAdmitted pythonSource
""", {"d": {}, "x": None, "y": 1})


def audit(case):
    if case.label == "protected conjunction uses stock handler selection":
        supplements = {"KeyError": KeyError}
    else:
        supplements = {}
    for placement in ("builtin", "preamble") if supplements else ("empty",):
        namespace = {"__builtins__": {}}
        target = namespace if placement == "preamble" else namespace["__builtins__"]
        target.update(supplements)
        observed = None
        try:
            exec(compile(case.source, case.label, "exec", dont_inherit=True, optimize=0), namespace)
        except Exception as error:
            observed = type(error), str(error)
        assert observed == case.error, (case.label, placement, observed, case.error)
        for name, expected in case.bindings.items():
            actual = namespace[name]
            assert type(actual) is type(expected) and actual == expected, (case.label, name, actual)
        assert all(name not in namespace for name in case.absent), (case.label, namespace)
        if "alias" in namespace:
            assert namespace["alias"] is namespace["d"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    root = "tests/python/programs/original/k-python/programs"
    pins = {name: STOCK["SUITE"]["pinned_source"](args.upstream, f"{root}/{name}", digest)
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
                      "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

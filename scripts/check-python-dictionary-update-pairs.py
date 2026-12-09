# SPDX-License-Identifier: MIT
"""Compare stock dictionary updates from exact pair displays with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


UPDATE = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-update.py")))
CALLBACK = UPDATE["CALLBACK"]
STOCK = UPDATE["STOCK"]
Case = UPDATE["Case"]
PIN = f'{UPDATE["READS"]["DIRECTORY"]}/dict-update-iterable.py'
PIN_SHA = "158f150cdc94b0c78e37f9f1ae0a76741e5aba21910c4a53d6fa72c9704e1fc9"

LEAN = UPDATE["LEAN"] + """
private def pairLength : RuntimeError :=
  .raisedInstance (.message .valueError
    (Core.Text.ofString "dictionary update sequence element #2 has length 3; 2 is required"))

private def nonSequence : RuntimeError :=
  Core.Closure.Class.typeError "cannot convert dictionary update sequence element #1 to a sequence"
"""


def cases(pin):
    yield Case("unchanged iterable update pin", pin, """
private def updated : List Core.Module.Dictionary.Entry := [entry 1 1, entry 2 2, entry 3 3]

#guard verifyBound pythonSource .normal (.ok ()) 4 [updated, updated] [("d", .dictionary ⟨1⟩)]
  [("d.update", .ok .none, none), ("d.update", .ok .none, none), ("d.update", .ok .none, none),
   ("___assertEqual", .ok .none, none)] [] updateSeed
""")
    yield Case("mixed displays use saved receiver and ordered live names", """d = {True: 10, 'x': 5}
alias = d
merge = d.update
d = {7: 7}
replacement = 8
merge(((1, replacement), ['y', 7], ['y', 9]))
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1
  [[(.scalar (.bool true), .scalar (.int 8)), textEntry "x" 5, textEntry "y" 9], [entry 7 7]]
  [("d", .dictionary ⟨2⟩), ("alias", .dictionary ⟨1⟩), ("merge", .boundDictionary .update ⟨1⟩)]
  [("merge", .ok .none, none)] [] updateSeed
""")
    yield Case("wrong length catches the stock error and keeps the prefix", """d = {1: 2}
alias = d
___assertRaises(ValueError, d.update, [[1, 9], [2, 3], [4, 5, 6], [6, 7]])
___assertEqual(alias, {1: 9, 2: 3})
""", """
#guard verifyBound pythonSource .normal (.ok ()) 2
  [[entry 1 9, entry 2 3], [entry 1 9, entry 2 3]]
  [("d", .dictionary ⟨1⟩), ("alias", .dictionary ⟨1⟩)]
  [("___assertRaises", .ok .none, some (.runtime pairLength)), ("___assertEqual", .ok .none, none)] [] updateSeed
""")
    yield Case("nonsequence error propagates after the first write", """d = {1: 2}
d.update(((1, 4), 99, (3, 5)))
late = 3
""", """
#guard verifyBound pythonSource (.raised nonSequence) (.error (.raised (.runtime nonSequence))) 1
  [[entry 1 4]] [("d", .dictionary ⟨1⟩)]
  [("d.update", .error (.raised (.runtime nonSequence)), none)] ["late"] updateSeed
""")
    yield Case("missing late operand prevents any update writes", """d = {1: 2}
d.update([[1, 8], [2, missing]])
late = 3
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing")) (.error (.raised (.runtime (.nameError "missing"))))
  1 [[entry 1 2]] [("d", .dictionary ⟨1⟩)] [] ["late"] updateSeed
""")
    yield Case("arity retains a later argument effect before any pair write", """d = {1: 2}
side = {3: 4}
___assertRaises(TypeError, d.update, [[1, 4]], side.clear())
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1 [[entry 1 2], []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime updateArity))] [] updateSeed
""")
    yield Case("stock text pairs split by code point", """d = {}
d.update([[1, 4], 'λx'])
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1
  [[entry 1 4, (.text (Core.Text.ofString "λ"), .text (Core.Text.ofString "x"))]]
  [("d", .dictionary ⟨1⟩)] [("d.update", .ok .none, none)] [] updateSeed
""")


def audit(case, definitions):
    for placement in (False, True):
        result, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("update", "clear"), AttributeError=AttributeError)
        match case.label:
            case "unchanged iterable update pin":
                assert result is None and list(scope["d"].items()) == [(1, 1), (2, 2), (3, 3)]
                assert [event for event, _ in calls] == ["c_return"] * 3
                assert all(receiver is scope["d"] for _, receiver in calls)
            case "mixed displays use saved receiver and ordered live names":
                assert result is None and scope["d"] == {7: 7}
                assert scope["merge"].__self__ is scope["alias"] and scope["d"] is not scope["alias"]
                assert list(scope["alias"].items()) == [(True, 8), ("x", 5), ("y", 9)]
                assert type(next(iter(scope["alias"]))) is bool
            case "wrong length catches the stock error and keeps the prefix":
                assert result is None and list(scope["alias"].items()) == [(1, 9), (2, 3)]
                assert scope["d"] is scope["alias"] and len(failures) == 1
                assert type(failures[0]) is ValueError
                assert failures[0].args == ("dictionary update sequence element #2 has length 3; 2 is required",)
            case "nonsequence error propagates after the first write":
                assert type(result) is TypeError and "late" not in scope and scope["d"] == {1: 4}
                assert result.args == ("cannot convert dictionary update sequence element #1 to a sequence",)
            case "missing late operand prevents any update writes":
                assert type(result) is NameError and result.name == "missing"
                assert scope["d"] == {1: 2} and "late" not in scope and not calls
            case "arity retains a later argument effect before any pair write":
                assert result is None and scope["side"] == {} and scope["d"] == {1: 2}
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("update expected at most 1 argument, got 2",)
            case "stock text pairs split by code point":
                assert result is None and list(scope["d"].items()) == [(1, 4), ("λ", "x")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pin = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, PIN_SHA)
    suite = list(cases(pin))
    definitions = CALLBACK["helpers"](args.upstream)
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                          [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pin": PIN, "sha256": PIN_SHA,
                      "placements": ["builtin", "preamble"], "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

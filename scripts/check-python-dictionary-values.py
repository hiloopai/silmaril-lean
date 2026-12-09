# SPDX-License-Identifier: MIT
"""Compare live dictionary values and flat stock sets with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


KEYS = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-keys.py")))
CALLBACK = KEYS["CALLBACK"]
STOCK = KEYS["STOCK"]
Case = KEYS["Case"]
PIN = f'{KEYS["MEMBERSHIP"]["READS"]["DIRECTORY"]}/dict-values.py'
PIN_SHA = "a4e856641b48f7eeac873b0dc23619b06788d84cdd0683620c6fb0d710b1cff1"

LEAN = KEYS["LEAN"] + """
private def number (value : Int) : Core.Module.Dictionary.Atom := .scalar (.int value)

private def valuesArity : RuntimeError :=
  Core.Closure.Class.typeError "dict.values() takes no arguments (1 given)"

private def valuesView (receiver : Nat) : Value := .dictionaryViewData .values ⟨receiver⟩
"""


def cases(pin):
    yield Case("unchanged dict-values pin", pin, """
#guard verifyKeys pythonSource .normal (.ok ()) 3
  [.dictionaryData [], valuesView 1, .stockSetData [], .stockSetData [],
   .dictionaryData [(number 1, number 2)], valuesView 5, .stockSetData [.atom (number 2)], .stockSetData [.atom (number 2)]]
  [("d", .dictionary ⟨5⟩)]
  [("d.values", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨4⟩), none), ("___assertEqual", .ok .none, none),
   ("d.values", .ok (.dictionaryView ⟨6⟩), none), ("set", .ok (.stockSet ⟨7⟩), none),
   ("___assertEqual", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime valuesArity))]
""")
    yield Case("saved values view sees live entries and deduplicates at conversion", """d = {'first': True, 'duplicate': 1, 'old': 'value'}
alias = d
saved = d.values
v = saved()
before = set(v)
d = {'other': 0}
alias['first'] = 9
del alias['old']
alias['new'] = 'added'
after = set(v)
fresh = saved()
again = set(fresh)
___assertEqual(after, {'added', 1, 9})
___assertEqual(again, after)
""", """
private def live : List Core.Module.Dictionary.Atom := [number 9, number 1, atom "added"]

#guard verifyKeys pythonSource .normal (.ok ()) 10
  [.dictionaryData [textEntry "first" 9, textEntry "duplicate" 1, (atom "new", atom "added")],
   valuesView 1, .stockSetData [.atom (.scalar (.bool true)), .atom (atom "value")],
   .dictionaryData [textEntry "other" 0], .stockSetData (live.map .atom),
   valuesView 1, .stockSetData (live.map .atom), .stockSetData ([atom "added", number 1, number 9].map .atom)]
  [("d", .dictionary ⟨4⟩), ("alias", .dictionary ⟨1⟩), ("saved", .boundDictionary .values ⟨1⟩),
   ("v", .dictionaryView ⟨2⟩), ("fresh", .dictionaryView ⟨6⟩),
   ("before", .stockSet ⟨3⟩), ("after", .stockSet ⟨5⟩), ("again", .stockSet ⟨7⟩)]
  [("saved", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨5⟩), none), ("saved", .ok (.dictionaryView ⟨6⟩), none),
   ("set", .ok (.stockSet ⟨7⟩), none), ("___assertEqual", .ok .none, none), ("___assertEqual", .ok .none, none)]
""")
    yield Case("wrong values arity keeps reached effects and skips view allocation", """d = {1: 2}
side = {0: 9}
___assertRaises(TypeError, d.values, side.clear())
""", """
#guard verifyKeys pythonSource .normal (.ok ()) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime valuesArity))]
""")
    yield Case("set display resolves every member before hashing", """d = {1: 2}
side = {0: 9}
___assertEqual(side.clear(), {d, missing})
late = 7
""", """
private def failure : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none)] ["late"]
""")
    yield Case("unhashable set member keeps earlier argument effects", """d = {1: 2}
side = {0: 9}
___assertEqual(side.clear(), {d, 7})
late = 7
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "unhashable type: 'dict'"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none)] ["late"]
""")
    yield Case("set displays keep the first equal atom", """first = True
second = 1
___assertEqual({first, second}, set())
late = 7
""", """
private def failure : RuntimeError := .raisedInstance (.assertionSetPair ⟨1⟩ ⟨2⟩)

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.stockSetData [.atom (.scalar (.bool true))], .stockSetData []]
  [("first", .bool true), ("second", .int 1)]
  [("set", .ok (.stockSet ⟨2⟩), none), ("___assertEqual", .error (.raised (.runtime failure)), none)] ["late"]
""")


def audit(case, definitions):
    for placement in (False, True):
        error, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("values", "clear"), set=set)
        match case.label:
            case "unchanged dict-values pin":
                assert error is None and scope["d"] == {1: 2}
                assert [event for event, _ in calls] == ["c_return", "c_return", "c_exception"]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.values() takes no arguments (1 given)",)
            case "saved values view sees live entries and deduplicates at conversion":
                assert error is None and scope["saved"].__self__ is scope["alias"]
                assert scope["d"] == {"other": 0} and scope["v"] is not scope["fresh"]
                assert list(scope["v"]) == list(scope["fresh"]) == [9, 1, "added"]
                assert scope["before"] == {1, "value"} and scope["after"] == scope["again"] == {9, 1, "added"}
                assert type(next(value for value in scope["before"] if value == 1)) is bool
                assert scope["after"] is not scope["again"]
            case "wrong values arity keeps reached effects and skips view allocation":
                assert error is None and scope["d"] == {1: 2} and scope["side"] == {}
                assert calls == [("c_return", scope["side"]), ("c_exception", scope["d"])]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.values() takes no arguments (1 given)",)
            case "set display resolves every member before hashing":
                assert type(error) is NameError and error.name == "missing"
                assert scope["d"] == {1: 2} and scope["side"] == {} and "late" not in scope
            case "unhashable set member keeps earlier argument effects":
                assert type(error) is TypeError and error.args == ("unhashable type: 'dict'",)
                assert scope["d"] == {1: 2} and scope["side"] == {} and "late" not in scope
            case "set displays keep the first equal atom":
                assert type(error) is AssertionError and error.args == (({True}, set()),)
                assert type(next(iter(error.args[0][0]))) is bool and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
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
                      "placements": ["builtin", "preamble"], "checks": [case.label for case in suite],
                      "whole_pin": "normal"}))


if __name__ == "__main__":
    main()

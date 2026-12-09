# SPDX-License-Identifier: MIT
"""Compare live dictionary item views and checked tuple set members with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


VALUES = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-values.py")))
CALLBACK = VALUES["CALLBACK"]
STOCK = VALUES["STOCK"]
Case = VALUES["Case"]
PIN = VALUES["PIN"].replace("dict-values.py", "dict-items.py")
PIN_SHA = "26447a3cccc9c5ca2c913730fadffe37f9f09078aa2a2190bc3aaaf789aaffed"

LEAN = VALUES["LEAN"] + """
private def itemsArity : RuntimeError :=
  Core.Closure.Class.typeError "dict.items() takes no arguments (1 given)"

private def itemsView (receiver : Nat) : Value := .dictionaryViewData .items ⟨receiver⟩
"""


def cases(pin):
    yield Case("unchanged dict-items pin", pin, """
private def pair : Core.Module.StockSet.Member := .tuple [number 1, number 2]

#guard verifyKeys pythonSource .normal (.ok ()) 3
  [.dictionaryData [], itemsView 1, .stockSetData [], .stockSetData [],
   .dictionaryData [(number 1, number 2)], itemsView 5, .stockSetData [pair], .stockSetData [pair]]
  [("d", .dictionary ⟨5⟩)]
  [("d.items", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨4⟩), none), ("___assertEqual", .ok .none, none),
   ("d.items", .ok (.dictionaryView ⟨6⟩), none), ("set", .ok (.stockSet ⟨7⟩), none),
   ("___assertEqual", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime itemsArity))]
""")
    yield Case("saved items view converts live ordered pairs", """d = {True: 'first', 'b': 2}
alias = d
saved = d.items
v = saved()
before = set(v)
d = {'other': 3}
alias[1] = 'changed'
del alias['b']
alias['c'] = 2
after = set(v)
fresh = saved()
___assertEqual(after, {('c', 2), (1, 'changed')})
""", """
private def kept : Core.Module.Dictionary.Atom := .scalar (.bool true)
private def pair : Core.Module.StockSet.Member := .tuple [kept, atom "changed"]
private def added : Core.Module.StockSet.Member := .tuple [atom "c", number 2]

#guard verifyKeys pythonSource .normal (.ok ()) 8
  [.dictionaryData [(kept, atom "changed"), textEntry "c" 2],
   itemsView 1, .stockSetData [.tuple [kept, atom "first"], .tuple [atom "b", number 2]],
   .dictionaryData [textEntry "other" 3], .stockSetData [pair, added],
   itemsView 1, .stockSetData [added, .tuple [number 1, atom "changed"]]]
  [("d", .dictionary ⟨4⟩), ("alias", .dictionary ⟨1⟩), ("saved", .boundDictionary .items ⟨1⟩),
   ("v", .dictionaryView ⟨2⟩), ("fresh", .dictionaryView ⟨6⟩),
   ("before", .stockSet ⟨3⟩), ("after", .stockSet ⟨5⟩)]
  [("saved", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨5⟩), none), ("saved", .ok (.dictionaryView ⟨6⟩), none),
   ("___assertEqual", .ok .none, none)]
""")
    yield Case("tuple deduplication preserves the first equal tuple and atom distinction", """first = True
pair = (first, 'x')
___assertEqual({pair, (1, 'x'), 1}, {(True, 'x'), 1, 7})
""", """
private def contents : List Core.Module.Dictionary.Atom := [.scalar (.bool true), atom "x"]
private def members : List Core.Module.StockSet.Member := [.tuple contents, .atom (number 1)]

private def failure : RuntimeError := .raisedInstance (.assertionSetPair ⟨2⟩ ⟨3⟩)

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.returnedTuple contents, .stockSetData members, .stockSetData (members ++ [.atom (number 7)])]
  [("pair", .tupleObject ⟨some 1, contents⟩), ("first", .bool true)]
  [("___assertEqual", .error (.raised (.runtime failure)), none)]
""")
    yield Case("reversed tuple components fail equality and retain both sets", """d = {1: 2}
___assertEqual(set(d.items()), {(2, 1)})
late = 7
""", """
private def unequal : RuntimeError := .raisedInstance (.assertionSetPair ⟨3⟩ ⟨4⟩)

#guard verifyKeys pythonSource (.raised unequal) (.error (.raised (.runtime unequal))) 1
  [.dictionaryData [(number 1, number 2)], itemsView 1,
   .stockSetData [.tuple [number 1, number 2]], .stockSetData [.tuple [number 2, number 1]]]
  [("d", .dictionary ⟨1⟩)]
  [("d.items", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("___assertEqual", .error (.raised (.runtime unequal)), none)] ["late"]
""")
    yield Case("wrong items arity retains earlier argument effects", """d = {1: 2}
side = {0: 9}
___assertRaises(TypeError, d.items, side.clear())
""", """
#guard verifyKeys pythonSource .normal (.ok ()) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime itemsArity))]
""")
    yield Case("later name read precedes tuple hashability checking", """d = {1: 2}
side = {0: 9}
___assertEqual(side.clear(), {(d, 7), missing})
late = 7
""", """
private def failure : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)] [("side.clear", .ok .none, none)] ["late"]
""")
    yield Case("unhashable tuple child retains earlier argument effects", """d = {1: 2}
side = {0: 9}
___assertEqual(side.clear(), {(d, 7), (1, 2)})
late = 7
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "unhashable type: 'dict'"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData []]
  [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)] [("side.clear", .ok .none, none)] ["late"]
""")


def audit(case, definitions):
    for placement in (False, True):
        error, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("items", "clear"), set=set)
        match case.label:
            case "unchanged dict-items pin":
                assert error is None and scope["d"] == {1: 2}
                assert [event for event, _ in calls] == ["c_return", "c_return", "c_exception"]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.items() takes no arguments (1 given)",)
            case "saved items view converts live ordered pairs":
                assert error is None and scope["saved"].__self__ is scope["alias"]
                assert scope["d"] == {"other": 3} and scope["v"] is not scope["fresh"]
                assert list(scope["v"]) == list(scope["fresh"]) == [(True, "changed"), ("c", 2)]
                assert type(next(iter(scope["v"]))[0]) is bool
                assert scope["before"] == {(True, "first"), ("b", 2)}
                assert scope["after"] == {(True, "changed"), ("c", 2)}
            case "tuple deduplication preserves the first equal tuple and atom distinction":
                assert type(error) is AssertionError
                left, right = error.args[0]
                assert left == {(1, "x"), 1} and right == {(1, "x"), 1, 7}
                assert type(next(member for member in left if type(member) is tuple)[0]) is bool
            case "reversed tuple components fail equality and retain both sets":
                assert type(error) is AssertionError and error.args == (({(1, 2)}, {(2, 1)}),)
                assert scope["d"] == {1: 2} and "late" not in scope
            case "wrong items arity retains earlier argument effects":
                assert error is None and scope["d"] == {1: 2} and scope["side"] == {}
                assert calls == [("c_return", scope["side"]), ("c_exception", scope["d"])]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.items() takes no arguments (1 given)",)
            case "later name read precedes tuple hashability checking":
                assert type(error) is NameError and error.name == "missing"
                assert scope["d"] == {1: 2} and scope["side"] == {} and "late" not in scope
            case "unhashable tuple child retains earlier argument effects":
                assert type(error) is TypeError and error.args == ("unhashable type: 'dict'",)
                assert scope["d"] == {1: 2} and scope["side"] == {} and "late" not in scope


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

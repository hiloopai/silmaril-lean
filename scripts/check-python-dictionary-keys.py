# SPDX-License-Identifier: MIT
"""Compare live stock dictionary keys and checked set conversion with CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


MEMBERSHIP = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-membership.py")))
CALLBACK = MEMBERSHIP["CALLBACK"]
STOCK = MEMBERSHIP["STOCK"]
Case = MEMBERSHIP["Case"]
PIN = f'{MEMBERSHIP["READS"]["DIRECTORY"]}/dict-keys.py'
PIN_SHA = "95917504c78829412439a6cfc1ab613a1ecd2e8a486345dd74249ef4faaea55b"

LEAN = MEMBERSHIP["LEAN"] + """
private def keysSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let space := membershipSeed placement
  let binding := ("set", Value.builtin .set)
  match placement with
  | .builtin => { space with builtins := binding :: space.builtins }
  | .preamble => { space with moduleGlobals := binding :: space.moduleGlobals }

private def atom (key : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString key)

private def keysArity : RuntimeError :=
  Core.Closure.Class.typeError "dict.keys() takes no arguments (1 given)"

private def verifyKeys (source : Source.Module) (ordinary : Completion)
    (completion : Except Seeded.ModuleFailure Unit) (invocations : Nat)
    (cells : List Value) (bindings : Bindings) (calls : List (String × Result × Option Raised))
    (absent : List String := []) : Bool :=
  verifyCells source ordinary completion invocations (some (.int 37) :: cells.map some)
    bindings calls absent keysSeed
"""


def cases(pin):
    yield Case("unchanged dict-keys pin", pin, """
#guard verifyKeys pythonSource .normal (.ok ()) 5
  [.dictionaryData [], .dictionaryViewData .keys ⟨1⟩, .stockSetData [], .stockSetData [],
   .dictionaryData [textEntry "a" 1, textEntry "b" 2], .dictionaryViewData .keys ⟨5⟩]
  [("d", .dictionary ⟨5⟩), ("k", .dictionaryView ⟨6⟩)]
  [("d.keys", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨4⟩), none), ("___assertEqual", .ok .none, none),
   ("d.keys", .ok (.dictionaryView ⟨6⟩), none),
   ("___assertIn", .ok .none, none), ("___assertIn", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime keysArity))]
""")
    yield Case("saved receiver and evolving view", """d = {True: 1, 'old': 2}
alias = d
saved = d.keys
v = saved()
before = set(v)
d = {'other': 3}
alias[1] = 4
del alias['old']
alias['new'] = 5
later = set(v)
v2 = saved()
again = set(v2)
expected = {'new': 0, 1: 0}
___assertEqual(later, set(expected.keys()))
___assertEqual(again, later)
""", """
private def kept : Core.Module.Dictionary.Atom := .scalar (.bool true)
private def live : List Core.Module.Dictionary.Atom := [kept, atom "new"]
private def opposite : List Core.Module.Dictionary.Atom := [atom "new", .scalar (.int 1)]

#guard verifyKeys pythonSource .normal (.ok ()) 10
  [.dictionaryData [(kept, .scalar (.int 4)), textEntry "new" 5], .dictionaryViewData .keys ⟨1⟩,
   .stockSetData [.atom kept, .atom (atom "old")], .dictionaryData [textEntry "other" 3], .stockSetData (live.map .atom),
   .dictionaryViewData .keys ⟨1⟩, .stockSetData (live.map .atom),
   .dictionaryData [textEntry "new" 0, (.scalar (.int 1), .scalar (.int 0))],
   .dictionaryViewData .keys ⟨8⟩, .stockSetData (opposite.map .atom)]
  [("d", .dictionary ⟨4⟩), ("alias", .dictionary ⟨1⟩), ("saved", .boundDictionary .keys ⟨1⟩),
   ("v", .dictionaryView ⟨2⟩), ("v2", .dictionaryView ⟨6⟩), ("before", .stockSet ⟨3⟩),
   ("later", .stockSet ⟨5⟩), ("again", .stockSet ⟨7⟩)]
  [("saved", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨5⟩), none), ("saved", .ok (.dictionaryView ⟨6⟩), none),
   ("set", .ok (.stockSet ⟨7⟩), none), ("expected.keys", .ok (.dictionaryView ⟨9⟩), none),
   ("set", .ok (.stockSet ⟨10⟩), none), ("___assertEqual", .ok .none, none),
   ("___assertEqual", .ok .none, none)]
""")
    yield Case("wrong bound arity retains reached argument effect", """d = {'a': 1}
side = {'b': 2}
___assertRaises(TypeError, d.keys, side.clear())
""", """
#guard verifyKeys pythonSource .normal (.ok ()) 1
  [.dictionaryData [textEntry "a" 1], .dictionaryData []] [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime keysArity))]
""")
    yield Case("nested call failure skips both conversions", """d = {'a': 1}
___assertEqual(set(d.keys(0)), set())
late = 7
""", """
#guard verifyKeys pythonSource (.raised keysArity) (.error (.raised (.runtime keysArity))) 1
  [.dictionaryData [textEntry "a" 1]] [("d", .dictionary ⟨1⟩)]
  [("d.keys", .error (.raised (.runtime keysArity)), none)] ["late"]
""")
    yield Case("callee lookup precedes view and later mutation", """d = {'a': 1}
___assertEqual(missing(d.keys()), d.clear())
late = 7
""", """
private def absentCallee : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised absentCallee) (.error (.raised (.runtime absentCallee))) 1
  [.dictionaryData [textEntry "a" 1]] [("d", .dictionary ⟨1⟩)] [] ["late"]
""")
    yield Case("set arity retains view allocation and reached dictionary clear", """d = {'a': 1}
set(d.keys(), d.clear())
late = 7
""", """
private def setArity : RuntimeError := Core.Closure.Class.typeError "set expected at most 1 argument, got 2"

#guard verifyKeys pythonSource (.raised setArity) (.error (.raised (.runtime setArity))) 1
  [.dictionaryData [], .dictionaryViewData .keys ⟨1⟩] [("d", .dictionary ⟨1⟩)]
  [("d.keys", .ok (.dictionaryView ⟨2⟩), none), ("d.clear", .ok .none, none),
   ("set", .error (.raised (.runtime setArity)), none)] ["late"]
""")
    yield Case("set on a noniterable scalar preserves its reached argument", """d = {'a': 1}
set(d.get('a'))
late = 7
""", """
private def scalarError : RuntimeError := Core.Closure.Class.typeError "'int' object is not iterable"

#guard verifyKeys pythonSource (.raised scalarError) (.error (.raised (.runtime scalarError))) 1
  [.dictionaryData [textEntry "a" 1]] [("d", .dictionary ⟨1⟩)]
  [("d.get", .ok (.int 1), none), ("set", .error (.raised (.runtime scalarError)), none)] ["late"]
""")
    yield Case("set equality failure retains both operands", """d = {'a': 1}
___assertEqual(set(d.keys()), set())
late = 7
""", """
private def unequal : RuntimeError := .raisedInstance (.assertionSetPair ⟨3⟩ ⟨4⟩)

#guard verifyKeys pythonSource (.raised unequal) (.error (.raised (.runtime unequal))) 1
  [.dictionaryData [textEntry "a" 1], .dictionaryViewData .keys ⟨1⟩, .stockSetData [.atom (atom "a")], .stockSetData []]
  [("d", .dictionary ⟨1⟩)]
  [("d.keys", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨4⟩), none), ("___assertEqual", .error (.raised (.runtime unequal)), none)] ["late"]
""")


def audit(case, definitions):
    for placement in (False, True):
        error, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("keys", "clear", "get"), set=set)
        match case.label:
            case "unchanged dict-keys pin":
                assert error is None and scope["k"] == {"a", "b"}
                assert type(scope["k"]) is type({}.keys())
                assert calls[-1] == ("c_exception", scope["d"])
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.keys() takes no arguments (1 given)",)
            case "saved receiver and evolving view":
                assert error is None and scope["d"] == {"other": 3}
                assert scope["saved"].__self__ is scope["alias"]
                assert scope["v"] is not scope["v2"] and list(scope["v"]) == [True, "new"]
                assert type(next(iter(scope["v"]))) is bool
                assert scope["before"] == {True, "old"} and scope["later"] == scope["again"] == {1, "new"}
                assert scope["later"] is not scope["again"]
            case "wrong bound arity retains reached argument effect":
                assert error is None and scope["d"] == {"a": 1} and scope["side"] == {}
                assert calls == [("c_return", scope["side"]), ("c_exception", scope["d"])]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.keys() takes no arguments (1 given)",)
            case "nested call failure skips both conversions":
                assert type(error) is TypeError and error.args == ("dict.keys() takes no arguments (1 given)",)
                assert calls == [("c_exception", scope["d"])] and "late" not in scope
            case "callee lookup precedes view and later mutation":
                assert type(error) is NameError and error.name == "missing"
                assert not calls and scope["d"] == {"a": 1} and "late" not in scope
            case "set arity retains view allocation and reached dictionary clear":
                assert type(error) is TypeError and error.args == ("set expected at most 1 argument, got 2",)
                assert calls == [("c_return", scope["d"]), ("c_return", scope["d"])]
                assert scope["d"] == {} and "late" not in scope
            case "set on a noniterable scalar preserves its reached argument":
                assert type(error) is TypeError and error.args == ("'int' object is not iterable",)
                assert calls == [("c_return", scope["d"])]
                assert scope["d"] == {"a": 1} and "late" not in scope
            case "set equality failure retains both operands":
                assert type(error) is AssertionError and error.args == (({"a"}, set()),)
                assert scope["d"] == {"a": 1} and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pin = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, PIN_SHA)
    suite = list(cases(pin))
    definitions = CALLBACK["helpers"](args.upstream, ("___assertEqual", "___assertRaises", "___assertIn"))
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

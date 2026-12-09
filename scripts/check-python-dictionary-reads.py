# SPDX-License-Identifier: MIT
"""Replay pinned dictionary reads, mutations and bound callbacks against CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


CALLBACK = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-callback.py")))
STOCK = CALLBACK["STOCK"]
Case = CALLBACK["Case"]
DIRECTORY = "tests/python/programs/original/lambda-py/python-reference/dict"
GET = "3ee2c46950b3621e29763f8c5a9ab4e1139b52a2f14213e661040726b4979d02"
GETITEM = "b378d88c094216e294b43b7d6504626948da36c2605fecfc0caa5274f651b85f"

LEAN = CALLBACK["LEAN"] + """
private def readSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let additional : Bindings := [("___assertIs", .helper .assertIs), ("KeyError", .exceptionClass .keyError)]
  let space := boundSeed placement
  match placement with
  | .builtin => { space with builtins := space.builtins ++ additional }
  | .preamble => { space with moduleGlobals := space.moduleGlobals ++ additional }

private def getArity : RuntimeError :=
  Core.Closure.Class.typeError "get expected at least 1 argument, got 0"

private def itemArity : RuntimeError :=
  Core.Closure.Class.typeError "dict.__getitem__() takes exactly one argument (0 given)"

private def missingItem : RuntimeError :=
  .missingDictionaryKey (.text (Core.Text.ofString "missing"))

private def numberPair : Core.Module.Dictionary.Entry :=
  (.scalar (.int 1), .scalar (.int 2))

private def textEntry (key : String) (value : Int) : Core.Module.Dictionary.Entry :=
  (.text (Core.Text.ofString key), .scalar (.int value))
"""


def cases(get, getitem):
    yield Case("unchanged get", get, """
#guard verifyBound pythonSource .normal (.ok ()) 7
  [[], [textEntry "a" 1, textEntry "b" 2]] [("d", .dictionary ⟨2⟩)]
  [("d.get", .ok .none, none), ("___assertIs", .ok .none, none),
   ("d.get", .ok (.int 3), none), ("___assertEqual", .ok .none, none),
   ("d.get", .ok .none, none), ("___assertIs", .ok .none, none),
   ("d.get", .ok (.int 3), none), ("___assertEqual", .ok .none, none),
   ("d.get", .ok (.int 1), none), ("___assertEqual", .ok .none, none),
   ("d.get", .ok (.int 1), none), ("___assertEqual", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime getArity))] [] readSeed
""")
    yield Case("unchanged getitem", getitem, """
#guard verifyBound pythonSource .normal (.ok ()) 9
  [[textEntry "a" 4, textEntry "c" 3], [textEntry "a" 4, textEntry "c" 3]] [("d", .dictionary ⟨1⟩)]
  [("d.__getitem__", .ok (.int 1), none), ("___assertEqual", .ok .none, none),
   ("d.__getitem__", .ok (.int 2), none), ("___assertEqual", .ok .none, none),
   ("d.__getitem__", .ok (.int 3), none), ("___assertEqual", .ok .none, none),
   ("d.__getitem__", .ok (.int 4), none), ("___assertEqual", .ok .none, none),
   ("___assertEqual", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime itemArity))] [] readSeed
""")
    yield Case("ordered store through live alias", """log = {}
d = {True: 2, 2: 3}
alias = d
def rhs():
    log[1] = 11
    return 7
def target():
    log[2] = 22
    return d
def key():
    log[3] = 33
    return 1
target()[key()] = rhs()
d = {}
alias[3] = 8
""", """
private def intEntry (key value : Int) : Core.Module.Dictionary.Entry :=
  (.scalar (.int key), .scalar (.int value))

#guard verifyBound pythonSource .normal (.ok ()) 2
  [[intEntry 1 11, intEntry 2 22, intEntry 3 33],
   [(.scalar (.bool true), .scalar (.int 7)), intEntry 2 3, intEntry 3 8], []]
  [("log", .dictionary ⟨1⟩), ("alias", .dictionary ⟨2⟩), ("d", .dictionary ⟨3⟩)]
  [("rhs", .ok (.int 7), none), ("target", .ok (.dictionary ⟨2⟩), none),
   ("key", .ok (.int 1), none)] [] readSeed
""")
    yield Case("key sees reached receiver and right-hand effects", """d = {1: 2}
rhs = {3: 4}
def target():
    d[2] = 3
    return d
target()[d.clear()] = rhs.clear()
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1
  [[(.scalar .none, .scalar .none)], []] [("d", .dictionary ⟨1⟩), ("rhs", .dictionary ⟨2⟩)]
  [("rhs.clear", .ok .none, none), ("target", .ok (.dictionary ⟨1⟩), none),
   ("d.clear", .ok .none, none)] [] readSeed
""")
    yield Case("receiver failure retains rhs and skips key", """rhs = {1: 2}
key = {3: 4}
missing[key.clear()] = rhs.clear()
late = 5
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing"))
  (.error (.raised (.runtime (.nameError "missing")))) 1
  [[], [(.scalar (.int 3), .scalar (.int 4))]] [("rhs", .dictionary ⟨1⟩), ("key", .dictionary ⟨2⟩)]
  [("rhs.clear", .ok .none, none)] ["late"] readSeed
""")
    yield Case("rhs failure skips both target operands", """receiver = {1: 2}
key = {3: 4}
receiver.clear()[key.clear()] = missing
late = 5
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing"))
  (.error (.raised (.runtime (.nameError "missing")))) 1
  [[numberPair], [(.scalar (.int 3), .scalar (.int 4))]]
  [("receiver", .dictionary ⟨1⟩), ("key", .dictionary ⟨2⟩)] [] ["late"] readSeed
""")
    yield Case("key failure retains rhs and receiver effects", """rhs = {1: 2}
receiver = {3: 4}
receiver.clear()[missing] = rhs.clear()
late = 5
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing"))
  (.error (.raised (.runtime (.nameError "missing")))) 1
  [[], []] [("rhs", .dictionary ⟨1⟩), ("receiver", .dictionary ⟨2⟩)]
  [("rhs.clear", .ok .none, none), ("receiver.clear", .ok .none, none)] ["late"] readSeed
""")
    yield Case("missing deletion retains reached effects and receiver", """d = {1: 2}
side = {3: 4}
del d[side.clear()]
late = 5
""", """
private def absentKey : RuntimeError := .missingDictionaryKey (.scalar .none)

#guard verifyBound pythonSource (.raised absentKey) (.error (.raised (.runtime absentKey))) 1
  [[numberPair], []] [("d", .dictionary ⟨1⟩), ("side", .dictionary ⟨2⟩)]
  [("side.clear", .ok .none, none)] ["late"] readSeed
""")
    yield Case("unsupported indexed target retains reached effects", """rhs = {1: 2}
receiver = {3: 4}
key = {5: 6}
receiver.clear()[key.clear()] = rhs.clear()
late = 7
""", """
#guard verifyBound pythonSource (.executorFault .unsupportedDictionaryOperand) (.error .unsupported) 1
  [[], [], []] [("rhs", .dictionary ⟨1⟩), ("receiver", .dictionary ⟨2⟩), ("key", .dictionary ⟨3⟩)]
  [("rhs.clear", .ok .none, none), ("receiver.clear", .ok .none, none), ("key.clear", .ok .none, none)]
  ["late"] readSeed
""")
    yield Case("callback checkpoint and read", """d = {'a': 1}
value = d.__getitem__('a')
___assertRaises(TypeError, d.__getitem__)
___assertRaises(KeyError, d.__getitem__, 'missing')
""", """
#guard verifyBound pythonSource .normal (.ok ()) 3
  [[textEntry "a" 1]] [("d", .dictionary ⟨1⟩), ("value", .int 1)]
  [("d.__getitem__", .ok (.int 1), none),
   ("___assertRaises", .ok .none, some (.runtime itemArity)),
   ("___assertRaises", .ok .none, some (.runtime missingItem))] [] readSeed
""")
    yield Case("saved receiver after rebinding", """d = {1: 2}
alias = d
read = d.get
d = {1: 7}
hit = read(1)
miss = read(9, 4)
""", """
#guard verifyBound pythonSource .normal (.ok ()) 2
  [[numberPair], [(.scalar (.int 1), .scalar (.int 7))]]
  [("d", .dictionary ⟨2⟩), ("alias", .dictionary ⟨1⟩), ("read", .boundDictionary .get ⟨1⟩),
   ("hit", .int 2), ("miss", .int 4)]
  [("read", .ok (.int 2), none), ("read", .ok (.int 4), none)] [] readSeed
""")
    yield Case("argument effect precedes live read", """d = {1: 2}
read = d.get
value = read(1, d.clear())
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1 [[]]
  [("d", .dictionary ⟨1⟩), ("read", .boundDictionary .get ⟨1⟩), ("value", .none)]
  [("d.clear", .ok .none, none), ("read", .ok .none, none)] [] readSeed
""")
    yield Case("wrong arity retains earlier effects", """d = {1: 2}
other = {3: 4}
___assertRaises(TypeError, d.get, 1, other.clear(), None)
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1 [[numberPair], []]
  [("d", .dictionary ⟨1⟩), ("other", .dictionary ⟨2⟩)]
  [("other.clear", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime
     (Core.Closure.Class.typeError "get expected at most 2 arguments, got 3")))] [] readSeed
""")
    yield Case("unmatched callback error retains earlier effects", """d = {1: 2}
other = {3: 4}
___assertRaises(TypeError, d.__getitem__, other.clear())
late = 9
""", """
private def missingNone : RuntimeError := .missingDictionaryKey (.scalar .none)

#guard verifyBound pythonSource (.raised missingNone) (.error (.raised (.runtime missingNone))) 1
  [[numberPair], []] [("d", .dictionary ⟨1⟩), ("other", .dictionary ⟨2⟩)]
  [("other.clear", .ok .none, none), ("___assertRaises", .error (.raised (.runtime missingNone)), none)]
  ["late"] readSeed
""")
    yield Case("read completion fails exception expectation", """d = {1: 2}
___assertRaises(TypeError, d.get, 1)
late = 9
""", """
#guard verifyBound pythonSource (.raised noRaise)
  (.error (.raised (.assertionError (.text "did not raise exception")))) 1
  [[numberPair]] [("d", .dictionary ⟨1⟩)]
  [("___assertRaises", .error (.raised (.assertionError (.text "did not raise exception"))), none)]
  ["late"] readSeed
""")


def audit(case, definitions):
    for placement in (False, True):
        result, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("get", "__getitem__", "clear"), KeyError=KeyError)
        match case.label:
            case "unchanged get":
                assert result is None and scope["d"] == {"a": 1, "b": 2}
                assert [kind for kind, _ in calls] == ["c_return"] * 6 + ["c_exception"]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("get expected at least 1 argument, got 0",)
            case "unchanged getitem":
                assert result is None and list(scope["d"].items()) == [("a", 4), ("c", 3)]
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("dict.__getitem__() takes exactly one argument (0 given)",)
            case "ordered store through live alias":
                assert result is None and scope["d"] == {} and scope["d"] is not scope["alias"]
                assert list(scope["log"].items()) == [(1, 11), (2, 22), (3, 33)]
                assert list(scope["alias"].items()) == [(True, 7), (2, 3), (3, 8)]
                assert type(next(iter(scope["alias"]))) is bool
            case "key sees reached receiver and right-hand effects":
                assert result is None and scope["d"] == {None: None} and scope["rhs"] == {}
                assert len(calls) == 2 and calls[0][1] is scope["rhs"] and calls[1][1] is scope["d"]
            case "receiver failure retains rhs and skips key":
                assert type(result) is NameError and result.name == "missing" and "late" not in scope
                assert scope["rhs"] == {} and scope["key"] == {3: 4}
                assert len(calls) == 1 and calls[0][1] is scope["rhs"]
            case "rhs failure skips both target operands":
                assert type(result) is NameError and result.name == "missing" and "late" not in scope
                assert scope["receiver"] == {1: 2} and scope["key"] == {3: 4} and not calls
            case "key failure retains rhs and receiver effects":
                assert type(result) is NameError and result.name == "missing" and "late" not in scope
                assert scope["rhs"] == scope["receiver"] == {} and len(calls) == 2
                assert calls[0][1] is scope["rhs"] and calls[1][1] is scope["receiver"]
            case "missing deletion retains reached effects and receiver":
                assert type(result) is KeyError and result.args == (None,) and "late" not in scope
                assert scope["d"] == {1: 2} and scope["side"] == {}
            case "unsupported indexed target retains reached effects":
                assert type(result) is TypeError and "late" not in scope
                assert scope["rhs"] == scope["receiver"] == scope["key"] == {}
                assert len(calls) == 3 and all(
                    operation == "c_return" and receiver is scope[name]
                    for (operation, receiver), name in zip(calls, ("rhs", "receiver", "key")))
            case "callback checkpoint and read":
                assert result is None and scope["d"] == {"a": 1} and scope["value"] == 1
                assert [type(error) for error in failures] == [TypeError, KeyError]
                assert failures[0].args == ("dict.__getitem__() takes exactly one argument (0 given)",)
                assert failures[1].args == ("missing",)
            case "saved receiver after rebinding":
                assert result is None and (scope["hit"], scope["miss"]) == (2, 4)
                assert scope["read"].__self__ is scope["alias"] and scope["alias"] == {1: 2}
                assert scope["d"] == {1: 7} and not failures
            case "argument effect precedes live read":
                assert result is None and scope["value"] is None and scope["d"] == {} and not failures
            case "wrong arity retains earlier effects":
                assert result is None and scope["d"] == {1: 2} and scope["other"] == {}
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("get expected at most 2 arguments, got 3",)
            case "unmatched callback error retains earlier effects":
                assert type(result) is KeyError and result.args == (None,) and failures == [result]
                assert scope["d"] == {1: 2} and scope["other"] == {} and "late" not in scope
            case "read completion fails exception expectation":
                assert type(result) is AssertionError and result.args == (CALLBACK["DIAGNOSTIC"],)
                assert scope["d"] == {1: 2} and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pinned_source = STOCK["SUITE"]["pinned_source"]
    get = pinned_source(args.upstream, f"{DIRECTORY}/dict-get.py", GET)
    getitem = pinned_source(args.upstream, f"{DIRECTORY}/dict-getitem.py", GETITEM)
    suite = list(cases(get, getitem))
    definitions = CALLBACK["helpers"](args.upstream, ("___assertEqual", "___assertRaises", "___assertIs"))
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                          [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "placements": ["builtin", "preamble"],
                      "pins": {"dict-get.py": GET, "dict-getitem.py": GETITEM},
                      "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

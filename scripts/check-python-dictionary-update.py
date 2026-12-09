# SPDX-License-Identifier: MIT
"""Compare checked stock dictionary update with the unchanged CPython pin."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


READS = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-reads.py")))
CALLBACK = READS["CALLBACK"]
STOCK = READS["STOCK"]
Case = READS["Case"]
PIN = f'{READS["DIRECTORY"]}/dict-update.py'
PIN_SHA = "fe4511364bc9290493179e2b3cbb98876eb47694df1833ec593cdf6717e23f3d"

LEAN = READS["LEAN"] + """
private def updateSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let additional : Bindings := [("AttributeError", .exceptionClass .attributeError)]
  let space := readSeed placement
  match placement with
  | .builtin => { space with builtins := space.builtins ++ additional }
  | .preamble => { space with moduleGlobals := space.moduleGlobals ++ additional }

private def updateNone : RuntimeError :=
  Core.Closure.Class.typeError "'NoneType' object is not iterable"

private def updateArity : RuntimeError :=
  Core.Closure.Class.typeError "update expected at most 1 argument, got 2"

private def entry (key value : Int) : Core.Module.Dictionary.Entry :=
  (.scalar (.int key), .scalar (.int value))
"""


def cases(pin):
    yield Case("unchanged update pin", pin, """
private def updated : List Core.Module.Dictionary.Entry := [entry 1 1, entry 2 2, entry 3 3]

#guard verifyBound pythonSource .normal (.ok ()) 7
  [updated, [entry 1 100], [entry 2 20], updated, updated, updated]
  [("d", .dictionary ⟨1⟩)]
  [("d.update", .ok .none, none), ("d.update", .ok .none, none), ("d.update", .ok .none, none),
   ("___assertEqual", .ok .none, none), ("d.update", .ok .none, none), ("___assertEqual", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime updateNone))] [] updateSeed
""")
    yield Case("saved receiver, equal key and self-update", """d = {True: 2, 2: 3}
alias = d
merge = d.update
d = {9: 9}
source = {1: 7, 3: 8}
merge(source)
alias.update(alias)
merge()
""", """
#guard verifyBound pythonSource .normal (.ok ()) 3
  [[(.scalar (.bool true), .scalar (.int 7)), entry 2 3, entry 3 8], [entry 9 9], [entry 1 7, entry 3 8]]
  [("d", .dictionary ⟨2⟩), ("alias", .dictionary ⟨1⟩), ("merge", .boundDictionary .update ⟨1⟩),
   ("source", .dictionary ⟨3⟩)]
  [("merge", .ok .none, none), ("alias.update", .ok .none, none), ("merge", .ok .none, none)] [] updateSeed
""")
    yield Case("update reads both dictionaries after reached argument effects", """d = {1: 1}
patch = {2: 2}
def source():
    d[3] = 3
    patch[2] = 20
    return patch
d.update(source())
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1
  [[entry 1 1, entry 3 3, entry 2 20], [entry 2 20]]
  [("d", .dictionary ⟨1⟩), ("patch", .dictionary ⟨2⟩)]
  [("source", .ok (.dictionary ⟨2⟩), none), ("d.update", .ok .none, none)] [] updateSeed
""")
    yield Case("tuple class aliases and arity retain reached effects", """d = {1: 2}
other = {3: 4}
first = ValueError
second = TypeError
___assertRaises((first, second), d.update, other.clear(), {})
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1 [[numberPair], [], []]
  [("d", .dictionary ⟨1⟩), ("other", .dictionary ⟨2⟩),
   ("first", .exceptionClass .valueError), ("second", .exceptionClass .typeError)]
  [("other.clear", .ok .none, none),
   ("___assertRaises", .ok .none, some (.runtime updateArity))] [] updateSeed
""")
    yield Case("unmatched tuple propagates exact error and reached effects", """d = {1: 2}
other = {3: 4}
___assertRaises((ValueError, AttributeError), d.update, other.clear())
late = 5
""", """
#guard verifyBound pythonSource (.raised updateNone) (.error (.raised (.runtime updateNone))) 1
  [[numberPair], []] [("d", .dictionary ⟨1⟩), ("other", .dictionary ⟨2⟩)]
  [("other.clear", .ok .none, none), ("___assertRaises", .error (.raised (.runtime updateNone)), none)]
  ["late"] updateSeed
""")
    yield Case("empty exception tuple catches nothing", """d = {1: 2}
___assertRaises((), d.update, None)
late = 5
""", """
#guard verifyBound pythonSource (.raised updateNone) (.error (.raised (.runtime updateNone))) 1
  [[numberPair]] [("d", .dictionary ⟨1⟩)]
  [("___assertRaises", .error (.raised (.runtime updateNone)), none)] ["late"] updateSeed
""")
    yield Case("tuple lookup failure precedes later arguments", """d = {1: 2}
___assertRaises((ValueError, missing), d.update, d.clear())
late = 5
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing")) (.error (.raised (.runtime (.nameError "missing"))))
  1 [[numberPair]] [("d", .dictionary ⟨1⟩)] [] ["late"] updateSeed
""")
    yield Case("normal callback retains merge through assertion", """d = {1: 2}
___assertRaises((TypeError, AttributeError), d.update, {3: 4})
late = 5
""", """
#guard verifyBound pythonSource (.raised noRaise)
  (.error (.raised (.assertionError (.text "did not raise exception")))) 1
  [[numberPair, entry 3 4], [entry 3 4]] [("d", .dictionary ⟨1⟩)]
  [("___assertRaises", .error (.raised (.assertionError (.text "did not raise exception"))), none)]
  ["late"] updateSeed
""")


def audit(case, definitions):
    for placement in (False, True):
        result, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("update", "clear"), AttributeError=AttributeError)
        match case.label:
            case "unchanged update pin":
                assert result is None and list(scope["d"].items()) == [(1, 1), (2, 2), (3, 3)]
                assert [kind for kind, _ in calls] == ["c_return"] * 4 + ["c_exception"]
                assert all(receiver is scope["d"] for _, receiver in calls)
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("'NoneType' object is not iterable",)
            case "saved receiver, equal key and self-update":
                assert result is None and scope["d"] == {9: 9} and scope["source"] == {1: 7, 3: 8}
                assert list(scope["alias"].items()) == [(True, 7), (2, 3), (3, 8)]
                assert type(next(iter(scope["alias"]))) is bool
                assert scope["merge"].__self__ is scope["alias"] and scope["d"] is not scope["alias"]
            case "update reads both dictionaries after reached argument effects":
                assert result is None and scope["patch"] == {2: 20}
                assert list(scope["d"].items()) == [(1, 1), (3, 3), (2, 20)]
            case "tuple class aliases and arity retain reached effects":
                assert result is None and scope["other"] == {} and scope["d"] == {1: 2}
                assert len(failures) == 1 and type(failures[0]) is TypeError
                assert failures[0].args == ("update expected at most 1 argument, got 2",)
            case "unmatched tuple propagates exact error and reached effects":
                assert type(result) is TypeError and failures == [result]
                assert result.args == ("'NoneType' object is not iterable",)
                assert scope["other"] == {} and scope["d"] == {1: 2} and "late" not in scope
            case "empty exception tuple catches nothing":
                assert type(result) is TypeError and failures == [result]
                assert result.args == ("'NoneType' object is not iterable",)
                assert scope["d"] == {1: 2} and "late" not in scope
            case "tuple lookup failure precedes later arguments":
                assert type(result) is NameError and result.name == "missing"
                assert scope["d"] == {1: 2} and "late" not in scope and not calls
            case "normal callback retains merge through assertion":
                assert type(result) is AssertionError and result.args == (CALLBACK["DIAGNOSTIC"],)
                assert scope["d"] == {1: 2, 3: 4} and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pinned_source = STOCK["SUITE"]["pinned_source"]
    pin = pinned_source(args.upstream, PIN, PIN_SHA)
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

# SPDX-License-Identifier: MIT
"""Compare checked dictionary truth with the unchanged CPython pin."""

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
PIN = f'{READS["DIRECTORY"]}/dict-bool.py'
PIN_SHA = "21bd9f8111e6b7bcccf2bba6cf8000f02a0adf0d7f135799f1a37b162bd3441d"

LEAN = READS["LEAN"] + """
private def truthSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let additional : Bindings := [("bool", .builtin .bool), ("___assertTrue", .helper .assertTrue)]
  let space := readSeed placement
  match placement with
  | .builtin => { space with builtins := space.builtins ++ additional }
  | .preamble => { space with moduleGlobals := space.moduleGlobals ++ additional }

private def boolArity : RuntimeError :=
  Core.Closure.Class.typeError "bool expected at most 1 argument, got 2"

private def falseIdentity : RuntimeError :=
  .raisedInstance (.assertionBooleanPair false true)

private def falseDictionary : RuntimeError :=
  .raisedInstance (.assertionDictionary ⟨1⟩)

open Core.Closure in
#guard match (Core.Closure.Value.dictionary ⟨0⟩).checkedStockTruth startingHeap with
  | .error .unsupportedDictionaryOperand => true
  | _ => false
"""


def cases(pin):
    yield Case("unchanged truth pin", pin, """
#guard verifyBound pythonSource .normal (.ok ()) 4 [[], [numberPair], [], [numberPair]] []
  [("___assertIs", .ok .none, none), ("___assertTrue", .ok .none, none),
   ("bool", .ok (.bool false), none), ("___assertIs", .ok .none, none),
   ("bool", .ok (.bool true), none), ("___assertIs", .ok .none, none)] [] truthSeed
""")
    yield Case("truth follows live aliases after stores and deletion", """d = {}
alias = d
check = bool
___assertIs(check(alias), False)
alias[1] = 2
___assertIs(not d, False)
___assertTrue(alias)
___assertIs(check(d), True)
del d[1]
d = {3: 4}
___assertIs(not alias, True)
___assertIs(check(alias), False)
""", """
#guard verifyBound pythonSource .normal (.ok ()) 8
  [[], [(.scalar (.int 3), .scalar (.int 4))]]
  [("d", .dictionary ⟨2⟩), ("alias", .dictionary ⟨1⟩), ("check", .builtin .bool)]
  [("check", .ok (.bool false), none), ("___assertIs", .ok .none, none),
   ("___assertIs", .ok .none, none), ("___assertTrue", .ok .none, none),
   ("check", .ok (.bool true), none), ("___assertIs", .ok .none, none),
   ("___assertIs", .ok .none, none),
   ("check", .ok (.bool false), none), ("___assertIs", .ok .none, none)] [] truthSeed
""")
    yield Case("stock conversion retains a reached operand clear", """d = {1: 2}
result = bool(d.clear())
""", """
#guard verifyBound pythonSource .normal (.ok ()) 1 [[]]
  [("d", .dictionary ⟨1⟩), ("result", .bool false)]
  [("d.clear", .ok .none, none), ("bool", .ok (.bool false), none)] [] truthSeed
""")
    yield Case("saved descriptor and rebound callee", """saved = bool
bool = 0
___assertIs(saved({}), False)
___assertIs(bool({1: 2}), True)
late = 3
""", """
#guard verifyBound pythonSource (.raised .notCallable) (.error (.raised (.runtime .notCallable))) 2
  [[], [numberPair]] [("saved", .builtin .bool), ("bool", .int 0)]
  [("saved", .ok (.bool false), none), ("___assertIs", .ok .none, none),
   ("bool", .error (.raised (.runtime .notCallable)), none)] ["late"] truthSeed
""")
    yield Case("negated display survives later missing callee", """___assertIs(not {}, missing({1: 2}))
late = 3
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing")) (.error (.raised (.runtime (.nameError "missing"))))
  1 [[]] [] [("missing", .error (.raised (.runtime (.nameError "missing"))), none)] ["late"] truthSeed
""")
    yield Case("arity retains reached clear and display", """d = {1: 2}
result = bool(d.clear(), {})
late = 3
""", """
#guard verifyBound pythonSource (.raised boolArity) (.error (.raised (.runtime boolArity))) 1
  [[], []] [("d", .dictionary ⟨1⟩)]
  [("d.clear", .ok .none, none), ("bool", .error (.raised (.runtime boolArity)), none)]
  ["result", "late"] truthSeed
""")
    yield Case("truth helper retains failing dictionary payload", """d = {}
___assertTrue(d)
late = 3
""", """
#guard verifyBound pythonSource (.raised falseDictionary) (.error (.raised (.runtime falseDictionary))) 1
  [[]] [("d", .dictionary ⟨1⟩)]
  [("___assertTrue", .error (.raised (.runtime falseDictionary)), none)] ["late"] truthSeed
""")
    yield Case("identity helper preserves both Boolean arguments", """___assertIs(bool({}), True)
late = 3
""", """
#guard verifyBound pythonSource (.raised falseIdentity) (.error (.raised (.assertionError (.booleanPair false true)))) 1
  [[]] [] [("bool", .ok (.bool false), none),
   ("___assertIs", .error (.raised (.assertionError (.booleanPair false true))), none)] ["late"] truthSeed
""")


def audit(case, definitions):
    for placement in (False, True):
        result, scope, calls, _ = CALLBACK["execute"](case.source, definitions, placement, bool=bool)
        match case.label:
            case "unchanged truth pin":
                assert result is None and (set(scope) - set(definitions) -
                                          {"__builtins__", "bool", "TypeError", "ValueError", "Exception"}) == set()
            case "truth follows live aliases after stores and deletion":
                assert result is None and scope["d"] == {3: 4} and scope["alias"] == {}
                assert scope["d"] is not scope["alias"] and scope["check"] is bool
            case "stock conversion retains a reached operand clear":
                assert result is None and scope["result"] is False and scope["d"] == {}
                assert len(calls) == 1 and calls[0][1] is scope["d"]
            case "saved descriptor and rebound callee":
                assert type(result) is TypeError and result.args == ("'int' object is not callable",)
                assert scope["saved"] is bool and scope["bool"] == 0 and "late" not in scope
            case "negated display survives later missing callee":
                assert type(result) is NameError and result.name == "missing" and "late" not in scope
            case "arity retains reached clear and display":
                assert type(result) is TypeError and result.args == ("bool expected at most 1 argument, got 2",)
                assert scope["d"] == {} and "result" not in scope and "late" not in scope
            case "truth helper retains failing dictionary payload":
                assert type(result) is AssertionError and len(result.args) == 1
                assert result.args[0] is scope["d"] and not scope["d"] and "late" not in scope
            case "identity helper preserves both Boolean arguments":
                assert type(result) is AssertionError and result.args == ((False, True),)
                assert all(type(value) is bool for value in result.args[0]) and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pin = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, PIN_SHA)
    suite = list(cases(pin))
    definitions = CALLBACK["helpers"](args.upstream, ("___assertEqual", "___assertRaises", "___assertIs", "___assertTrue"))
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

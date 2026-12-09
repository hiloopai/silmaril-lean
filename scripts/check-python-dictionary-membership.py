# SPDX-License-Identifier: MIT
"""Compare dictionary membership and its pinned helpers with CPython."""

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
PIN = f'{READS["DIRECTORY"]}/dict-contains.py'
PIN_SHA = "0c332db6fa0a67a1bb17c14e6c29fde320f86631830e2186dfab877bca166f18"

LEAN = READS["LEAN"] + """
private def membershipSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let additional : Bindings := [("___assertIn", .helper .assertIn),
    ("___assertNotIn", .helper .assertNotIn), ("___assertTrue", .helper .assertTrue),
    ("___assertFalse", .helper .assertFalse)]
  let space := readSeed placement
  match placement with
  | .builtin => { space with builtins := space.builtins ++ additional }
  | .preamble => { space with moduleGlobals := space.moduleGlobals ++ additional }

private def unhashable : RuntimeError :=
  Core.Closure.Class.typeError "unhashable type: 'dict'"

private def containsArity : RuntimeError :=
  Core.Closure.Class.typeError "dict.__contains__() takes exactly one argument (2 given)"

private def assertionPair (key : Core.Module.Dictionary.Atom) : RuntimeError :=
  .raisedInstance (.assertionDictionaryPair key ⟨1⟩)

/- The native operand can evaluate a heap effect before reading its receiver.
Both profiles must retain that effect when the receiver faults. -/
private def reachedMembershipOperand (receiver : String)
    (expected : Except RuntimeError Core.Closure.Value) : Bool := Id.run do
  let (object, heap) := startingHeap.materializeDictionary [(.scalar .none, .scalar (.int 1))]
  let globals : Core.Closure.Executor.GlobalLookup := fun name =>
    if name == "clear" then some (.boundDictionary .clear object)
    else if name == "dictionary" then some (.dictionary object) else none
  let layout : Core.Closure.Layout := ⟨0, 0, 0⟩
  let frame : Core.Closure.Frame layout := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  let body : Core.Closure.Executor.Body layout :=
    .ret (.dictionaryMembership false (.preparedCall (.global "clear") []) (.readGlobal receiver))
  let (events, ordinary) := Core.Closure.Executor.runPrefixWith (fun _ => none) globals .missing 20
    (.running heap frame body [])
  let (otherEvents, finite) := Core.Closure.Finite.Executor.runPrefixWith ∅ globals .missing 20
    (.running ⟨tableOf heap, frame⟩ body [])
  let .finished reached result := ordinary | return false
  let .finished projected other := finite | return false
  return reprStr result == reprStr expected && reprStr other == reprStr expected &&
    events.map eventView == otherEvents.map eventView && heapView reached == heapView projected.project &&
    reached.dictionaryEntries? object == some []

#guard reachedMembershipOperand "dictionary" (.ok (.bool false))
#guard reachedMembershipOperand "missing_receiver" (.error (.nameError "missing_receiver"))
"""


def cases(pin):
    yield Case("unchanged membership pin", pin, """
#guard verifyBound pythonSource .normal (.ok ()) 6
  [[], [textEntry "a" 1, textEntry "b" 2]] [("d", .dictionary ⟨2⟩)]
  [("___assertNotIn", .ok .none, none), ("___assertFalse", .ok .none, none),
   ("___assertTrue", .ok .none, none), ("___assertIn", .ok .none, none),
   ("___assertIn", .ok .none, none), ("___assertNotIn", .ok .none, none)] [] membershipSeed
""")
    yield Case("key equivalence and live aliases after mutation", """d = {True: 2, 2: 3, 3: 4}
alias = d
probe = alias.__contains__
alias[1] = 8
___assertTrue(1 in alias)
___assertTrue(True in d)
___assertFalse(8 in d)
del alias[2]
___assertTrue(2 not in d)
___assertIn(1, d)
d = {}
found = probe(1)
""", """
#guard verifyBound pythonSource .normal (.ok ()) 8
  [[(.scalar (.bool true), .scalar (.int 8)), (.scalar (.int 3), .scalar (.int 4))], []]
  [("d", .dictionary ⟨2⟩), ("alias", .dictionary ⟨1⟩), ("found", .bool true),
   ("probe", .boundDictionary .contains ⟨1⟩)]
  [("___assertTrue", .ok .none, none), ("___assertTrue", .ok .none, none),
   ("___assertFalse", .ok .none, none), ("___assertTrue", .ok .none, none),
   ("___assertIn", .ok .none, none), ("probe", .ok (.bool true), none)] [] membershipSeed
""")
    yield Case("caught key error and arity before key validation", """d = {1: 2}
bad = {}
side = {3: 4}
___assertRaises(TypeError, d.__contains__, bad)
___assertRaises(TypeError, d.__contains__, bad, side.clear())
""", """
#guard verifyBound pythonSource .normal (.ok ()) 2
  [[numberPair], [], []] [("d", .dictionary ⟨1⟩), ("bad", .dictionary ⟨2⟩), ("side", .dictionary ⟨3⟩)]
  [("___assertRaises", .ok .none, some (.runtime unhashable)),
   ("side.clear", .ok .none, none), ("___assertRaises", .ok .none, some (.runtime containsArity))]
  [] membershipSeed
""")
    yield Case("unmatched key error retains reached allocation", """d = {1: 2}
___assertRaises(ValueError, d.__contains__, {})
late = 3
""", """
#guard verifyBound pythonSource (.raised unhashable) (.error (.raised (.runtime unhashable))) 1
  [[numberPair], []] [("d", .dictionary ⟨1⟩)]
  [("___assertRaises", .error (.raised (.runtime unhashable)), none)] ["late"] membershipSeed
""")
    yield Case("membership assertion preserves the key and receiver", """d = {'a': 1}
___assertIn('b', d)
late = 3
""", """
private def rejectedMembership : RuntimeError := assertionPair (.text (Core.Text.ofString "b"))

#guard verifyBound pythonSource (.raised rejectedMembership) (.error (.raised (.runtime rejectedMembership))) 1
  [[textEntry "a" 1]] [("d", .dictionary ⟨1⟩)]
  [("___assertIn", .error (.raised (.runtime rejectedMembership)), none)] ["late"] membershipSeed
""")
    yield Case("negative assertion preserves the original probe tag", """d = {True: 2}
___assertNotIn(1, d)
late = 3
""", """
private def rejectedMembership : RuntimeError := assertionPair (.scalar (.int 1))

#guard verifyBound pythonSource (.raised rejectedMembership) (.error (.raised (.runtime rejectedMembership))) 1
  [[(.scalar (.bool true), .scalar (.int 2))]] [("d", .dictionary ⟨1⟩)]
  [("___assertNotIn", .error (.raised (.runtime rejectedMembership)), none)] ["late"] membershipSeed
""")
    yield Case("key lookup precedes receiver lookup", """d = {}
___assertFalse(missing_key in d)
""", """
#guard verifyBound pythonSource (.raised (.nameError "missing_key"))
  (.error (.raised (.runtime (.nameError "missing_key")))) 1
  [[]] [("d", .dictionary ⟨1⟩)] [] [] membershipSeed
""")
    yield Case("negated membership propagates an unhashable key", """d = {}
___assertTrue(d not in d)
""", """
#guard verifyBound pythonSource (.raised unhashable) (.error (.raised (.runtime unhashable))) 1
  [[]] [("d", .dictionary ⟨1⟩)] [] [] membershipSeed
""")
    yield Case("tuple source remains outside dictionary membership", """t = tuple((1, 2, 3))
___assertTrue(1 in t)
""", """
#guard match compile pythonSource with
  | .error _ => true
  | .ok _ => false
""")


def audit(case, definitions):
    for placement in (False, True):
        result, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("__contains__", "clear"), tuple=tuple)
        match case.label:
            case "unchanged membership pin":
                assert result is None and list(scope["d"].items()) == [("a", 1), ("b", 2)]
            case "key equivalence and live aliases after mutation":
                assert result is None and scope["d"] == {} and scope["found"] is True
                assert scope["probe"].__self__ is scope["alias"]
                assert list(scope["alias"].items()) == [(True, 8), (3, 4)]
                assert type(next(iter(scope["alias"]))) is bool
            case "caught key error and arity before key validation":
                assert result is None and scope["d"] == {1: 2} and scope["side"] == {}
                assert [type(error) for error in failures] == [TypeError, TypeError]
                assert [error.args for error in failures] == [
                    ("unhashable type: 'dict'",), ("dict.__contains__() takes exactly one argument (2 given)",)]
                assert [kind for kind, _ in calls] == ["c_exception", "c_return", "c_exception"]
            case "unmatched key error retains reached allocation":
                assert type(result) is TypeError and failures == [result]
                assert result.args == ("unhashable type: 'dict'",) and "late" not in scope
            case "membership assertion preserves the key and receiver" | "negative assertion preserves the original probe tag":
                assert type(result) is AssertionError and "late" not in scope
                key = "b" if case.label.startswith("membership") else 1
                ((argument, receiver),) = result.args
                assert type(argument) is type(key) and argument == key and receiver is scope["d"]
            case "key lookup precedes receiver lookup":
                assert type(result) is NameError and result.name == "missing_key"
            case "negated membership propagates an unhashable key":
                assert type(result) is TypeError and result.args == ("unhashable type: 'dict'",)
            case "tuple source remains outside dictionary membership":
                assert result is None and scope["t"] == (1, 2, 3)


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
    definitions = CALLBACK["helpers"](args.upstream, (
        "___assertEqual", "___assertRaises", "___assertIs", "___assertIn",
        "___assertNotIn", "___assertTrue", "___assertFalse"))
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                          [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    checks = [case.label for case in suite] + ["native membership retains prior operand effects"]
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pin": PIN, "sha256": PIN_SHA,
                      "placements": ["builtin", "preamble"], "checks": checks}))


if __name__ == "__main__":
    main()

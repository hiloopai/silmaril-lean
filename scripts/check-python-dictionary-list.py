# SPDX-License-Identifier: MIT
"""Compare checked dictionary-key and flat-tuple list copies with CPython."""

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
PIN = f'{READS["DIRECTORY"]}/dict-list.py'
PIN_SHA = "7e939d52f39afc0f628e0caac5a41c04f729f0c0bd1acf2eeb7d715b09cc073e"
TUPLE_PIN = "tests/python/programs/original/lambda-py/python-reference/tuple/tuple-to-list.py"
TUPLE_PIN_SHA = "afbacce1e8da7ed7ebf67d9d68385f23b5db47e386ff20824891b109543d4418"

LEAN = READS["LEAN"] + """
private def listSeed (placement : Seeded.SeedPlacement) : Namespace :=
  let space := readSeed placement
  let bindings : Bindings := [("list", .builtin .list), ("type", .stockTypeClass), ("object", .stockObjectClass)]
  match placement with
  | .builtin => { space with builtins := bindings ++ space.builtins }
  | .preamble => { space with moduleGlobals := bindings ++ space.moduleGlobals }

private def flatList (address : Nat) (contents : List Core.Module.TupleDispatch.Element) : Value :=
  .flatList ⟨address, contents⟩

private def keyText (name : String) : Core.Module.TupleDispatch.Element :=
  .text (Core.Text.ofString name)

private def verifyLists (source : Source.Module) (ordinary : Completion)
    (completion : Except Seeded.ModuleFailure Unit) (invocations : Nat)
    (cells : List Value) (bindings : Bindings) (calls : List (String × Result × Option Raised))
    (absent : List String := []) : Bool :=
  verifyCells source ordinary completion invocations (some (.int 37) :: cells.map some)
    bindings calls absent listSeed

#guard
  match Core.Closure.Executor.prepareStockList some startingHeap
      [Core.Closure.Value.tupleObject ⟨some 0, [.scalar (.int 1)]⟩] with
  | .error .unsupportedPreparedCall => true
  | _ => false

#guard
  match Core.Closure.invokeStockType startingHeap some
      [Core.Closure.Value.flatList ⟨0, [.scalar (.int 1)]⟩] with
  | .error .unsupportedPreparedCall => true
  | _ => false
"""


def cases(pin, tuple_pin):
    yield Case("unchanged dict-list pin", pin, """
private def contents := [keyText "a", keyText "b"]

#guard verifyLists pythonSource .normal (.ok ()) 2
  [.dictionaryData [], flatList 2 [], flatList 3 [], .dictionaryData [textEntry "a" 1, textEntry "b" 2],
   flatList 5 contents, flatList 6 contents]
  [("d1", .dictionary ⟨1⟩), ("d2", .dictionary ⟨4⟩)]
  [("list", .ok (flatList 2 []), none), ("___assertEqual", .ok .none, none),
   ("list", .ok (flatList 6 contents), none), ("___assertEqual", .ok .none, none)]

#guard
  match compile pythonSource with
  | .error _ => false
  | .ok compiled =>
    let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
    let ordinary := match state with
      | .finished residual (.raised (.nameError "___assertEqual")) =>
        heapView residual.heap == [some (.dictionaryData [])]
      | _ => false
    ordinary &&
      (Seeded.run .empty compiled).completion == .error (.raised (.runtime (.nameError "___assertEqual"))) &&
      [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
        let result := Seeded.run (Seeded.legacySeed placement) compiled
        result.completion == .error (.raised (.runtime (.nameError "list"))) &&
          heapView result.heap == [some (.dictionaryData [])]
""")
    yield Case("fresh snapshot uses saved stock descriptor and live ordered keys", """d = {True: 2, 'a': 3}
alias = d
make = list
first = make(alias)
list = None
alias[1] = 5
del alias['a']
alias['b'] = 6
second = make(alias)
third = make(alias)
___assertEqual(first, [True, 'a'])
___assertEqual(second, [True, 'b'])
""", """
private def original := [.scalar (.bool true), keyText "a"]
private def updated := [.scalar (.bool true), keyText "b"]
private def firstKey : Core.Module.Dictionary.Entry := (.scalar (.bool true), .scalar (.int 5))

#guard verifyLists pythonSource .normal (.ok ()) 8
  [.dictionaryData [firstKey, textEntry "b" 6], flatList 2 original, flatList 3 updated, flatList 4 updated,
   flatList 5 original, flatList 6 updated]
  [("d", .dictionary ⟨1⟩), ("alias", .dictionary ⟨1⟩), ("make", .builtin .list),
   ("first", flatList 2 original), ("second", flatList 3 updated), ("third", flatList 4 updated), ("list", .none)]
  [("make", .ok (flatList 2 original), none), ("make", .ok (flatList 3 updated), none),
   ("make", .ok (flatList 4 updated), none), ("___assertEqual", .ok .none, none),
   ("___assertEqual", .ok .none, none)]
""")
    yield Case("equality mismatch preserves both lists", """d = {'λ': 2, 'a': 3}
___assertEqual(list(d), ['a', 'λ'])
late = 3
""", """
private def failure : RuntimeError := .raisedInstance (.assertionListPair ⟨2⟩ ⟨3⟩)
private def lhs := [keyText "λ", keyText "a"]
private def rhs := [keyText "a", keyText "λ"]

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [textEntry "λ" 2, textEntry "a" 3], flatList 2 lhs, flatList 3 rhs] [("d", .dictionary ⟨1⟩)]
  [("list", .ok (flatList 2 lhs), none), ("___assertEqual", .error (.raised (.runtime failure)), none)] ["late"]
""")
    yield Case("arity failure keeps argument writes and allocates no list", """d = {'a': 1}
list(d, d.clear())
late = 3
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "list expected at most 1 argument, got 2"

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData []] [("d", .dictionary ⟨1⟩)]
  [("d.clear", .ok .none, none), ("list", .error (.raised (.runtime failure)), none)] ["late"]
""")
    yield Case("zero arguments and noniterable scalar", """empty = list()
scalar = None
list(scalar)
late = 3
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "'NoneType' object is not iterable"

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 2
  [flatList 1 []] [("empty", flatList 1 []), ("scalar", .none)]
  [("list", .ok (flatList 1 []), none), ("list", .error (.raised (.runtime failure)), none)] ["late"]
""")

    yield Case("unchanged tuple-to-list pin", tuple_pin, """
private def contents : List Core.Module.TupleDispatch.Element := [.scalar (.int 1), .scalar (.int 2), .scalar (.int 3)]

#guard verifyLists pythonSource .normal (.ok ()) 3
  [flatList 1 contents, flatList 2 contents] [("l", flatList 1 contents)]
  [("list", .ok (flatList 1 contents), none), ("type", .ok (.builtin .list), none),
   ("___assertEqual", .ok .none, none), ("___assertEqual", .ok .none, none)]
""")
    yield Case("copied tuple contents, saved callables and fresh lists", """item = True
t = (item, 'λ', None)
alias = t
make = list
query = type
a = make(alias)
list = None
type = None
t = ()
b = make(alias)
empty = make(t)
again = make(t)
saved = a
kind = query(b)
___assertEqual(kind, make)
___assertEqual(a, [True, 'λ', None])
___assertEqual(b, a)
""", """
private def contents : List Core.Module.TupleDispatch.Element := [.scalar (.bool true), keyText "λ", .scalar .none]

#guard verifyLists pythonSource .normal (.ok ()) 8
  [.returnedTuple contents, flatList 2 contents, flatList 3 contents,
   flatList 4 [], flatList 5 [], flatList 6 contents]
  [("alias", .tupleObject ⟨some 1, contents⟩), ("t", .returnedTuple []),
   ("a", flatList 2 contents), ("b", flatList 3 contents), ("saved", flatList 2 contents),
   ("empty", flatList 4 []), ("again", flatList 5 []), ("kind", .builtin .list),
   ("make", .builtin .list), ("query", .stockTypeClass), ("list", .none), ("type", .none)]
  [("make", .ok (flatList 2 contents), none), ("make", .ok (flatList 3 contents), none),
   ("make", .ok (flatList 4 []), none), ("make", .ok (flatList 5 []), none),
   ("query", .ok (.builtin .list), none),
   ("___assertEqual", .ok .none, none), ("___assertEqual", .ok .none, none), ("___assertEqual", .ok .none, none)]
""")
    yield Case("distinct stock class comparison retains both classes", """l = list((1,))
___assertEqual(type(l), object)
late = 7
""", """
private def contents : List Core.Module.TupleDispatch.Element := [.scalar (.int 1)]
private def mismatch : RuntimeError := .raisedInstance (.assertionStockClassPair .list .object)

#guard verifyLists pythonSource (.raised mismatch) (.error (.raised (.runtime mismatch))) 2
  [flatList 1 contents] [("l", flatList 1 contents)]
  [("list", .ok (flatList 1 contents), none), ("type", .ok (.builtin .list), none),
   ("___assertEqual", .error (.raised (.runtime mismatch)), none)] ["late"]
""")
    yield Case("tuple call arity keeps completed argument effect", """d = {1: 2}
t = (1, 2)
list(t, d.clear())
late = 7
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "list expected at most 1 argument, got 2"

#guard verifyLists pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData []] [("d", .dictionary ⟨1⟩)]
  [("d.clear", .ok .none, none), ("list", .error (.raised (.runtime failure)), none)] ["late"]
""")
    yield Case("type arity retains the reached list and argument effect", """d = {1: 2}
l = list((1,))
type(l, d.clear())
late = 7
""", """
private def contents : List Core.Module.TupleDispatch.Element := [.scalar (.int 1)]

#guard verifyLists pythonSource (.raised (.typeArity 2)) (.error (.raised (.runtime (.typeArity 2)))) 2
  [.dictionaryData [], flatList 2 contents] [("d", .dictionary ⟨1⟩), ("l", flatList 2 contents)]
  [("list", .ok (flatList 2 contents), none), ("d.clear", .ok .none, none),
   ("type", .error (.raised (.runtime (.typeArity 2))), none)] ["late"]
""")

def audit(case, definitions):
    for placement in (False, True):
        error, scope, _, _ = CALLBACK["execute"](case.source, definitions, placement, list=list, type=type, object=object)
        match case.label:
            case "unchanged dict-list pin":
                assert error is None and scope["d1"] == {} and list(scope["d2"]) == ["a", "b"]
            case "fresh snapshot uses saved stock descriptor and live ordered keys":
                first, second, third = (scope[key] for key in ("first", "second", "third"))
                assert error is None and first == [True, "a"] and second == third == [True, "b"]
                assert type(second[0]) is bool and second is not third
                assert scope["d"] is scope["alias"] and list(scope["alias"].items()) == [(True, 5), ("b", 6)]
                assert scope["make"] is list and scope["list"] is None
            case "equality mismatch preserves both lists":
                assert type(error) is AssertionError and error.args == ((["λ", "a"], ["a", "λ"]),)
                assert "late" not in scope
            case "arity failure keeps argument writes and allocates no list":
                assert type(error) is TypeError and error.args == ("list expected at most 1 argument, got 2",)
                assert scope["d"] == {} and "late" not in scope
            case "zero arguments and noniterable scalar":
                assert type(error) is TypeError and error.args == ("'NoneType' object is not iterable",)
                assert scope["empty"] == [] and "late" not in scope
            case "unchanged tuple-to-list pin":
                assert error is None and type(scope["l"]) is list and scope["l"] == [1, 2, 3]
            case "copied tuple contents, saved callables and fresh lists":
                assert error is None and scope["alias"] == (True, "λ", None) and scope["t"] == ()
                assert scope["a"] == scope["b"] == [True, "λ", None] and scope["a"] is not scope["b"]
                assert type(scope["a"][0]) is bool and scope["saved"] is scope["a"]
                assert scope["empty"] == scope["again"] == [] and scope["empty"] is not scope["again"]
                assert scope["kind"] is scope["make"] is list and scope["query"] is type
                assert scope["list"] is scope["type"] is None
            case "distinct stock class comparison retains both classes":
                assert type(error) is AssertionError and error.args == ((list, object),)
                assert scope["l"] == [1] and "late" not in scope
            case "tuple call arity keeps completed argument effect":
                assert type(error) is TypeError and error.args == ("list expected at most 1 argument, got 2",)
                assert scope["d"] == {} and scope["t"] == (1, 2) and "late" not in scope
            case "type arity retains the reached list and argument effect":
                assert type(error) is TypeError and error.args == ("type() takes 1 or 3 arguments",)
                assert scope["d"] == {} and scope["l"] == [1] and "late" not in scope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pin = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, PIN_SHA)
    tuple_pin = STOCK["SUITE"]["pinned_source"](args.upstream, TUPLE_PIN, TUPLE_PIN_SHA)
    suite = list(cases(pin, tuple_pin))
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
                      "whole_pin": "normal", "tuple_pin": TUPLE_PIN, "tuple_sha256": TUPLE_PIN_SHA,
                      "tuple_conversion": "normal"}))


if __name__ == "__main__":
    main()

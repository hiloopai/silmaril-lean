# SPDX-License-Identifier: MIT
"""Compare live dictionary receivers and stock set algebra with CPython."""

import argparse
import ast
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


ITEMS = runpy.run_path(str(Path(__file__).with_name("check-python-dictionary-items.py")))
CALLBACK = ITEMS["CALLBACK"]
STOCK = ITEMS["STOCK"]
Case = ITEMS["Case"]
DIRECTORY = Path(ITEMS["PIN"]).parent
PINS = {
    "keys": ("dict-set-keys.py", "c55e87d987a919ec4a229dd09c4579bc0df3026e08f71d77a2889c86933e0ec0"),
    "items": ("dict-values-set.py", "82541b7f1bbd99c9013905e60cb7adeb001c902133ac502d671bd27668a96ab1"),
}

LEAN = ITEMS["LEAN"] + """
private def diagonal (keys : List Int) : List Core.Module.Dictionary.Entry :=
  keys.map fun key => (number key, number key)

private def unsupportedReceiver (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source (.scalar .expressionProfile)) => true
  | _ => false

private def fixedPrefix (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (_, execution) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished reached .normal := execution | return false
  let spaces := [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble]
  return reached.heap.next == 6 && spaces.all fun space =>
    let result := Seeded.run space compiled
    result.completion.isOk && heapView result.heap == heapView reached.heap

private abbrev Member := Core.Module.StockSet.Member

private def equalSet (heap : Heap) (id : Nat) (expected : List Member) : Bool :=
  (heap.stockSetMembers? ⟨id⟩).any fun actual =>
    Core.Module.StockSet.equalContents actual expected

private def fullAlgebra (source : Source.Module) (members : Int → Member) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let expected : List (List Int) := [[], [1, 2], [3], [4], [1, 2], [], [1, 2, 3], [3], [1, 2, 4]]
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let space := keysSeed placement
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let (_, .finished final .normal) := runPrefix compiled.table 512 initial | return false
    let seeded := Seeded.run space compiled startingHeap
    return observed compiled.table rows 512 initial == some 12 && seeded.completion.isOk &&
      seeded.residual.builtins == space.builtins && seeded.heap.next == 25 &&
      heapView final.heap == heapView seeded.heap &&
      expected.zipIdx.all fun (keys, index) =>
        let result := 7 + 2 * index
        equalSet seeded.heap result (keys.map members) && equalSet seeded.heap (result + 1) (keys.map members)

private def fixedAlgebra (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (_, .finished final (.raised (.nameError "___assertEqual"))) :=
    runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions) | return false
  let empty := Seeded.run Namespace.empty compiled
  let missing name := Except.error (Seeded.ModuleFailure.raised (.runtime (.nameError name)))
  return final.heap.next == 6 && empty.completion == missing "___assertEqual" &&
    heapView final.heap == heapView empty.heap &&
    [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
      let seeded := Seeded.run (Seeded.legacySeed placement) compiled
      seeded.completion == missing "set" && seeded.heap.next == 7 && equalSet seeded.heap 6 []

private def representatives (source : Source.Module) (expected : List (String × List Member)) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let space := keysSeed placement
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let (_, .finished final .normal) := runPrefix compiled.table 512 initial | return false
    let seeded := Seeded.run space compiled startingHeap
    return (observed compiled.table rows 512 initial).isSome && seeded.completion.isOk &&
      heapView final.heap == heapView seeded.heap && expected.all fun (name, payload) =>
        match seeded.residual.lookupGlobal name with
        | some (.stockSet identity) => seeded.heap.stockSetMembers? identity == some payload
        | _ => false

private def liveAlias (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let reached := Seeded.run (keysSeed .preamble) compiled startingHeap
  let some (.dictionaryView identity) := reached.residual.lookupGlobal "again" | return false
  let some (.items, object) := reached.heap.dictionaryView? identity | return false
  let some changed := reached.heap.write ⟨object.address⟩ (.dictionaryData [textEntry "later" 8]) | return false
  let .ok (.stockSet result) residual := Core.Closure.Executor.invokeStockSet .ordinary changed some
    [Core.Closure.Value.dictionaryView identity] | return false
  return residual.stockSetMembers? result == some [.tuple [atom "later", number 8]] &&
    residual.stockSetMembers? ⟨4⟩ == some [.tuple [.scalar (.bool true), atom "last"], .tuple [number 3, atom "three"]]
"""


def cases(pins):
    for kind, pin in pins.items():
        lines = pin.splitlines(keepends=True)
        yield Case(f"unchanged {kind} receiver prefix", "".join(lines[:3]), f"""
#guard verifyKeys pythonSource .normal (.ok ()) 3
  [.dictionaryData (diagonal [1, 2]), .dictionaryViewData .{kind} ⟨1⟩,
   .dictionaryData (diagonal [1, 2, 3]), .dictionaryViewData .{kind} ⟨3⟩,
   .dictionaryData (diagonal [4]), .dictionaryViewData .{kind} ⟨5⟩]
  [("k1", .dictionaryView ⟨2⟩), ("k2", .dictionaryView ⟨4⟩), ("k3", .dictionaryView ⟨6⟩)]
  [("dict.{kind}", .ok (.dictionaryView ⟨2⟩), none), ("dict.{kind}", .ok (.dictionaryView ⟨4⟩), none),
   ("dict.{kind}", .ok (.dictionaryView ⟨6⟩), none)]
#guard fixedPrefix pythonSource
""")
        member = "fun n => .atom (number n)" if kind == "keys" else "fun n => .tuple [number n, number n]"
        yield Case(f"unchanged {kind} algebra", pin, f"""
#guard fullAlgebra pythonSource ({member})
#guard fixedAlgebra pythonSource
""")
    yield Case("saved literal receiver stays live through two views", """saved = {True: 'first', 1: 'last', 3: 'three'}.items
view = saved()
again = saved()
first = set(view)
view = {7: 'new'}.items()
second = set(again)
""", """
private def kept : Core.Module.Dictionary.Atom := .scalar (.bool true)
private def contents : List Core.Module.StockSet.Member :=
  [.tuple [kept, atom "last"], .tuple [number 3, atom "three"]]

#guard verifyKeys pythonSource .normal (.ok ()) 5
  [.dictionaryData [(kept, atom "last"), (number 3, atom "three")],
   .dictionaryViewData .items ⟨1⟩, .dictionaryViewData .items ⟨1⟩, .stockSetData contents,
   .dictionaryData [(number 7, atom "new")], .dictionaryViewData .items ⟨5⟩, .stockSetData contents]
  [("saved", .boundDictionary .items ⟨1⟩), ("again", .dictionaryView ⟨3⟩), ("first", .stockSet ⟨4⟩),
   ("view", .dictionaryView ⟨6⟩), ("second", .stockSet ⟨7⟩)]
  [("saved", .ok (.dictionaryView ⟨2⟩), none), ("saved", .ok (.dictionaryView ⟨3⟩), none),
   ("set", .ok (.stockSet ⟨4⟩), none), ("dict.items", .ok (.dictionaryView ⟨6⟩), none),
   ("set", .ok (.stockSet ⟨7⟩), none)]

#guard liveAlias pythonSource
""")
    yield Case("literal values receiver in a nested argument call", """___assertEqual(set({1: 2}.values()), {2})
""", """
#guard verifyKeys pythonSource .normal (.ok ()) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryViewData .values ⟨1⟩,
   .stockSetData [.atom (number 2)], .stockSetData [.atom (number 2)]] []
  [("dict.values", .ok (.dictionaryView ⟨2⟩), none), ("set", .ok (.stockSet ⟨3⟩), none),
   ("___assertEqual", .ok .none, none)]
""")
    yield Case("literal receiver before reached argument effect and arity failure", """side = {1: 2}
{2: 3}.items(side.clear())
late = 7
""", """
#guard verifyKeys pythonSource (.raised itemsArity) (.error (.raised (.runtime itemsArity))) 1
  [.dictionaryData [], .dictionaryData [(number 2, number 3)]] [("side", .dictionary ⟨1⟩)]
  [("side.clear", .ok .none, none), ("dict.items", .error (.raised (.runtime itemsArity)), none)] ["late"]
""")
    yield Case("literal receiver allocates before a literal argument call", """{2: 3}.items({4: 5}.keys())
late = 7
""", """
#guard verifyKeys pythonSource (.raised itemsArity) (.error (.raised (.runtime itemsArity))) 1
  [.dictionaryData [(number 2, number 3)], .dictionaryData [(number 4, number 5)],
   .dictionaryViewData .keys ⟨2⟩] []
  [("dict.keys", .ok (.dictionaryView ⟨3⟩), none),
   ("dict.items", .error (.raised (.runtime itemsArity)), none)] ["late"]
""")
    yield Case("argument lookup failure retains the allocated receiver", """view = {'a': 1}.keys(missing)
late = 7
""", """
private def missing : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised missing) (.error (.raised (.runtime missing))) 1
  [.dictionaryData [textEntry "a" 1]] [] [] ["view", "late"]
""")
    yield Case("outer callee lookup skips literal receiver allocation", """missing({1: 2}.keys())
late = 7
""", """
private def missing : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised missing) (.error (.raised (.runtime missing))) 1 [] [] [] ["late"]
""")
    yield Case("equal representatives in view and set algebra", """left = {True: 0}.keys()
right = {1: 9}.keys()
longer = {1: 9, 'extra': 3}.keys()
as_set = set(right)
view_tie = left & right
reverse = right & left
small_view = left & longer
mixed_tie = as_set & left
set_tie = set(left) & as_set
keep_left = left | right
same_difference = left - right
same_xor = left ^ right
items = {True: False}.items()
other = {1: 0}.items()
item_tie = items & other
display_tie = {(1, 0)} & items
item_union = items | other
item_xor = items ^ other
""", """
private def trueMember : Member := .atom (.bool true)
private def intMember : Member := .atom (number 1)

#guard representatives pythonSource
  [("view_tie", [intMember]), ("reverse", [trueMember]), ("small_view", [trueMember]),
   ("mixed_tie", [trueMember]), ("set_tie", [intMember]), ("keep_left", [trueMember]),
   ("same_difference", []), ("same_xor", []), ("item_tie", [.tuple [number 1, number 0]]),
   ("display_tie", [.tuple [.bool true, .bool false]]),
   ("item_union", [.tuple [.bool true, .bool false]]), ("item_xor", [])]
""")
    yield Case("live operands and two fresh results", """d = {1: 0, 'old': 2}
alias = d
view = d.keys()
other = {1: 10}.keys()
before = view - other
d = {8: 8}
del alias['old']
alias['new'] = 5
after = view - other
same = view - other
""", """
#guard verifyKeys pythonSource .normal (.ok ()) 7
  [.dictionaryData [(number 1, number 0), textEntry "new" 5], .dictionaryViewData .keys ⟨1⟩,
   .dictionaryData [(number 1, number 10)], .dictionaryViewData .keys ⟨3⟩, .stockSetData [.atom (atom "old")],
   .dictionaryData [(number 8, number 8)], .stockSetData [.atom (atom "new")], .stockSetData [.atom (atom "new")]]
  [("alias", .dictionary ⟨1⟩), ("view", .dictionaryView ⟨2⟩), ("before", .stockSet ⟨5⟩),
   ("after", .stockSet ⟨7⟩), ("same", .stockSet ⟨8⟩)]
  [("d.keys", .ok (.dictionaryView ⟨2⟩), none), ("dict.keys", .ok (.dictionaryView ⟨4⟩), none)]
""")
    yield Case("left effect and right allocation precede operator error", """d = {1: 2}
result = d.clear() | {2: 3}.keys()
late = 7
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "'NoneType' object is not iterable"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [], .dictionaryData [(number 2, number 3)], .dictionaryViewData .keys ⟨2⟩]
  [("d", .dictionary ⟨1⟩)]
  [("d.clear", .ok .none, none), ("dict.keys", .ok (.dictionaryView ⟨3⟩), none)] ["result", "late"]
""")
    yield Case("left failure skips right effect", """d = {1: 2}
result = {2: 3}.items(0) ^ d.clear()
late = 7
""", """
#guard verifyKeys pythonSource (.raised itemsArity) (.error (.raised (.runtime itemsArity))) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryData [(number 2, number 3)]]
  [("d", .dictionary ⟨1⟩)] [("dict.items", .error (.raised (.runtime itemsArity)), none)] ["result", "late"]
""")
    yield Case("right lookup failure preserves the completed left call", """result = {1: 2}.keys() - missing
late = 7
""", """
private def failure : RuntimeError := .nameError "missing"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [(number 1, number 2)], .dictionaryViewData .keys ⟨1⟩] []
  [("dict.keys", .ok (.dictionaryView ⟨2⟩), none)] ["result", "late"]
""")
    yield Case("unhashable tuple element skips the other operand", """d = {1: 2}
result = {(0, d)} | d.keys()
late = 7
""", """
private def failure : RuntimeError := Core.Closure.Class.typeError "unhashable type: 'dict'"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.dictionaryData [(number 1, number 2)]] [("d", .dictionary ⟨1⟩)] [] ["result", "late"]
""")
    yield Case("stock set and noniterable use operator type error", """result = set() & 3
late = 7
""", """
private def failure : RuntimeError :=
  Core.Closure.Class.typeError "unsupported operand type(s) for &: 'set' and 'int'"

#guard verifyKeys pythonSource (.raised failure) (.error (.raised (.runtime failure))) 1
  [.stockSetData []] [] [("set", .ok (.stockSet ⟨1⟩), none)] ["result", "late"]
""")
    yield Case("computed dictionary key stays outside the literal profile", """key = 1
view = {key: 2}.keys()
""", """
#guard unsupportedReceiver pythonSource
""")


def audit(case, definitions):
    for placement in (False, True):
        error, scope, calls, failures = CALLBACK["execute"](
            case.source, definitions, placement, ("items", "keys", "values", "clear"), set=set)
        if case.label.startswith("unchanged "):
            assert error is None and not failures
            kind = case.label.split()[1]
            expected = ([1, 2], [1, 2, 3], [4])
            if kind == "items":
                expected = tuple([(key, key) for key in keys] for keys in expected)
            for name, contents in zip(("k1", "k2", "k3"), expected, strict=True):
                assert type(scope[name]) is type(getattr({}, kind)())
                assert list(scope[name]) == contents
            assert [event for event, _ in calls] == ["c_return"] * 3
            continue
        match case.label:
            case "saved literal receiver stays live through two views":
                assert error is None
                pairs = {(True, "last"), (3, "three")}
                assert scope["first"] == scope["second"] == pairs and scope["first"] is not scope["second"]
                original = scope["saved"].__self__
                assert list(original.items()) == [(True, "last"), (3, "three")]
                assert type(next(iter(original))) is bool
                assert calls[0][1] is calls[1][1] is original and calls[2][1] is not original
                original.clear()
                original["later"] = 8
                assert set(scope["again"]) == {("later", 8)}
                assert set(scope["view"]) == {(7, "new")} and scope["first"] == pairs
            case "literal values receiver in a nested argument call":
                assert error is None and calls == [("c_return", {1: 2})]
            case "literal receiver before reached argument effect and arity failure":
                assert type(error) is TypeError and error.args == ("dict.items() takes no arguments (1 given)",)
                assert calls == [("c_return", scope["side"]), ("c_exception", {2: 3})]
                assert scope["side"] == {} and "late" not in scope
            case "literal receiver allocates before a literal argument call":
                assert type(error) is TypeError and error.args == ("dict.items() takes no arguments (1 given)",)
                assert calls == [("c_return", {4: 5}), ("c_exception", {2: 3})] and "late" not in scope
            case "argument lookup failure retains the allocated receiver":
                assert type(error) is NameError and error.name == "missing"
                assert not calls and "view" not in scope and "late" not in scope
            case "outer callee lookup skips literal receiver allocation":
                assert type(error) is NameError and error.name == "missing"
                assert not calls and "late" not in scope
            case "equal representatives in view and set algebra":
                assert error is None
                for name in ("view_tie", "reverse", "small_view", "mixed_tie", "set_tie", "keep_left"):
                    assert scope[name] == {1}
                    expected_type = int if name in ("view_tie", "set_tie") else bool
                    assert type(next(iter(scope[name]))) is expected_type
                assert scope["same_difference"] == scope["same_xor"] == scope["item_xor"] == set()
                for name, expected_type in (("item_tie", int), ("item_union", bool), ("display_tie", bool)):
                    assert scope[name] == {(1, 0)}
                    assert tuple(map(type, next(iter(scope[name])))) == (expected_type, expected_type)
            case "live operands and two fresh results":
                assert error is None
                assert scope["before"] == {"old"} and scope["after"] == scope["same"] == {"new"}
                assert scope["after"] is not scope["same"]
                assert set(scope["view"]) == {1, "new"} and set(scope["other"]) == {1}
            case "left effect and right allocation precede operator error":
                assert type(error) is TypeError and error.args == ("'NoneType' object is not iterable",)
                assert scope["d"] == {} and "result" not in scope and "late" not in scope
                assert calls == [("c_return", scope["d"]), ("c_return", {2: 3})]
            case "left failure skips right effect":
                assert type(error) is TypeError and error.args == ("dict.items() takes no arguments (1 given)",)
                assert scope["d"] == {1: 2} and "result" not in scope and "late" not in scope
                assert calls == [("c_exception", {2: 3})]
            case "right lookup failure preserves the completed left call":
                assert type(error) is NameError and error.name == "missing"
                assert calls == [("c_return", {1: 2})] and "result" not in scope and "late" not in scope
            case "unhashable tuple element skips the other operand":
                assert type(error) is TypeError and error.args == ("unhashable type: 'dict'",)
                assert not calls and "result" not in scope and "late" not in scope
            case "stock set and noniterable use operator type error":
                assert type(error) is TypeError
                assert error.args == ("unsupported operand type(s) for &: 'set' and 'int'",)
                assert "result" not in scope and "late" not in scope
            case "computed dictionary key stays outside the literal profile":
                assert error is None and list(scope["view"]) == [1]


def algebra_inventory(pin):
    return [(node.lineno, type(node.op).__name__) for node in ast.walk(ast.parse(pin))
            if isinstance(node, ast.BinOp)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pins = {kind: STOCK["SUITE"]["pinned_source"](args.upstream, str(DIRECTORY / name), digest)
            for kind, (name, digest) in PINS.items()}
    inventory = {kind: algebra_inventory(pin) for kind, pin in pins.items()}
    assert all(operators == [(5, "Sub"), (6, "Sub"), (7, "Sub"), (8, "Sub"), (9, "BitAnd"),
                             (10, "BitAnd"), (11, "BitOr"), (12, "BitXor"), (13, "BitXor")]
               for operators in inventory.values())
    suite = list(cases(pins))
    definitions = CALLBACK["helpers"](args.upstream)
    for case in suite:
        audit(case, definitions)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                            [(case.source, case.check) for case in suite], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS, "algebra": inventory,
                      "placements": ["builtin", "preamble"], "checks": [case.label for case in suite],
                      "receiver_prefix": "normal", "full_algebra": "normal"}))


if __name__ == "__main__":
    main()

# SPDX-License-Identifier: MIT
"""Compare live exact lists and selected legacy pins with CPython."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


INDEX = runpy.run_path(str(Path(__file__).with_name("check-python-sequence-index.py")))
STOCK = INDEX["STOCK"]
Case = INDEX["Case"]
PINS = {
    "testlists9.py": "441eb6a8ad4e7ad47ec224c3eb39d8e970c00cc6a23e9837aa30c92b7882b0c6",
    "testlists10.py": "06e876acb6b271c368ad78103e1fe4be73a91be72efe931d077937767cb8addb",
    "testlists11.py": "11d13454ba9d49d418ef26ce6eb1827628e6d768df62393f623de85e90ff2c30",
    "testsuper2.py": "9e710f5c499851cd2e11700e24bca27a248dd5117c9e31fca48f42f349a9d3ec",
    "testtry10.py": "b60c3cd69ff25fc1ec3802e01cdbbe5fa1f617d7933f53010173f1720e3ceaad",
    "testtry3.py": "fc489453951912d1106b57a129682eee4059ca48339238abd593a0018f323376",
    "testtry7.py": "76a7b152350d645fa78513762e7b2d00d430e6a6ad33d91c4000ed0c9fe838fc",
    "nested-else.py": "382e1f729bc7036dc652a8e07566dcaa1f1e4452b02ccc76c2bc899b5b092cef",
    "nested.py": "2df964b6133b964d1619307a91c0697b43805226218bef2e6ec931fea4c89320",
    "simple-extend.py": "64730d2fc333b342ffd5665646bd40f0213c9fc2d9304c48b3ff0331b885d0a6",
    "simple-append.py": "da1dd22b9cb9a9b249a1e2c4e274487560580521a61bac68cc773660845c7225",
    "test_list_assign.py": "41d27dce71a371631618e0041cf8bc49acbb03d2a7710b6cf50b585e6ababfbe",
}

LEAN = INDEX["LEAN"] + """
private def supplementSpace (bindings : Bindings) : Seeded.SeedPlacement → Namespace
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def typeSpace := supplementSpace [("TypeError", .exceptionClass .typeError)]
private def indexOnlySpace := supplementSpace [("IndexError", .exceptionClass .indexError)]
private def runtimeSpace := supplementSpace [("RuntimeError", .exceptionClass .runtimeError)]
private def nameSpace := supplementSpace [("NameError", .exceptionClass .nameError)]

private def nestedHandlers (useFalse : Bool) :=
  supplementSpace ([("Exception", .exceptionClass .exception), ("___assertTrue", .helper .assertTrue)] ++
    if useFalse then [("___assertFalse", .helper .assertFalse)] else [])

private def noSpace (_ : Seeded.SeedPlacement) : Namespace := .empty

private def listCell (address : Nat) (items : List Core.Module.TupleDispatch.Element) : Value :=
  .flatList ⟨address, items⟩

private def atom (value : String) : Core.Module.TupleDispatch.Element :=
  .text (Core.Text.ofString value)

private def appendMembers (child : Nat) : List Core.Closure.ListMember :=
  ([1, 2, 3, 4] : List Int).map (fun n => .atom (.int n)) ++ [.list ⟨child, []⟩]

private def cycleUnsupported (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let initial := State.ready (seed .empty) compiled.instructions
  let (_, .finished reached (.executorFault .unsupportedPreparedCall)) :=
    runPrefix compiled.table 512 initial | return false
  let seeded := Seeded.run .empty compiled
  return seeded.completion == .error .unsupported && countProjected compiled.table rows 512 initial == some 2 &&
    heapView reached.heap == [some (flatListCell 0 [])] && heapView seeded.heap == heapView reached.heap

private def notAdmitted (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source _) => true
  | _ => false
"""


def cases(pins):
    yield Case("unchanged simple append pin", pins["simple-append.py"], """
#guard verifyIndex pythonSource none 5 [flatListCell 0 [4, 5], flatListCell 1 [4], flatListCell 2 [4, 5]]
  [("l", flatListCell 0 [])] [] true Seeded.legacySeed 2
#guard verifyIndex pythonSource (some (.nameError "___assertEqual")) 3
  [flatListCell 0 [4]] [("l", flatListCell 0 [])] [] true noSpace
""", {"l": [4, 5]})
    yield Case("unchanged simple extend pin", pins["simple-extend.py"], """
#guard verifyIndex pythonSource none 7
  [flatListCell 0 [4, 5, 6], flatListCell 1 [], flatListCell 2 [], flatListCell 3 [4],
   flatListCell 4 [4], flatListCell 5 [5, 6], flatListCell 6 [4, 5, 6]]
  [("l", flatListCell 0 [])] [] true Seeded.legacySeed 3
#guard verifyIndex pythonSource (some (.nameError "___assertEqual")) 3
  [flatListCell 0 [], flatListCell 1 []] [("l", flatListCell 0 [])] [] true noSpace
""", {"l": [4, 5, 6]})
    yield Case("unchanged list assignment pin", pins["test_list_assign.py"], """
#guard verifyIndex pythonSource none 3 [flatListCell 0 [4, 2], flatListCell 1 [4, 2]]
  [("l", flatListCell 0 [1, 2])] [] true noSpace
#guard verifyIndex pythonSource none 3 [flatListCell 0 [4, 2], flatListCell 1 [4, 2]]
  [("l", flatListCell 0 [1, 2])] [] true Seeded.legacySeed
""", {"l": [4, 2]})
    yield Case("unchanged extend pin", pins["testlists9.py"], """
#guard verifyIndex pythonSource none 4 [flatListCell 0 [1, 2, 3, 4, 5, 6], flatListCell 1 [1, 2, 3, 4, 5, 6]]
  [("x", flatListCell 0 [1, 2, 3]), ("y", .int 5)] [] true typeSpace
#guard verifyIndex pythonSource (some (.nameError "TypeError")) 4
  [flatListCell 0 [1, 2, 3, 4, 5, 6], flatListCell 1 [1, 2, 3, 4, 5, 6]]
  [("x", flatListCell 0 [1, 2, 3])] ["y"] true noSpace
""", {"x": [1, 2, 3, 4, 5, 6], "y": 5})
    yield Case("flat append prefix", "".join(pins["testlists10.py"].splitlines(keepends=True)[:3]), """
#guard verifyIndex pythonSource none 3 [flatListCell 0 [1, 2, 3, 4], flatListCell 1 [1, 2, 3, 4]]
  [("x", flatListCell 0 [1, 2, 3])] [] true noSpace
""", {"x": [1, 2, 3, 4]})
    yield Case("nested append prefix", "".join(pins["testlists10.py"].splitlines(keepends=True)[:4]), """
#guard verifyIndex pythonSource none 4
  [.nestedListData ⟨0, [.int 1, .int 2, .int 3]⟩ (appendMembers 2), flatListCell 1 [1, 2, 3, 4], flatListCell 2 []]
  [("x", flatListCell 0 [1, 2, 3])] [] true noSpace
""", {"x": [1, 2, 3, 4, []]})
    yield Case("unchanged nested append pin", pins["testlists10.py"], """
private def expectedHeap : List Value :=
  [.nestedListData ⟨0, [.int 1, .int 2, .int 3]⟩ (appendMembers 2), flatListCell 1 [1, 2, 3, 4],
   flatListCell 2 [], flatListCell 3 [], .nestedListData ⟨4, []⟩ (appendMembers 3)]
#guard verifyIndex pythonSource none 5 expectedHeap
  [("x", flatListCell 0 [1, 2, 3])] [] true noSpace
#guard verifyIndex pythonSource none 5 expectedHeap
  [("x", flatListCell 0 [1, 2, 3])] [] true Seeded.legacySeed
""", {"x": [1, 2, 3, 4, []]})
    yield Case("indexed store prefix", "".join(pins["testlists11.py"].splitlines(keepends=True)[:5]), """
private def contents : List Core.Module.TupleDispatch.Element := [atom "1", .int 2, .int 3, atom "4", .int 5]
#guard verifyIndex pythonSource none 4 [listCell 0 contents, listCell 1 contents]
  [("x", flatListCell 0 [1, 2, 3, 4, 5])] [] true noSpace
""", {"x": ["1", 2, 3, "4", 5]})
    protected = "".join(pins["testlists11.py"].splitlines(keepends=True)[:8]) + "  pass\n"
    yield Case("protected indexed store", protected, """
private def contents : List Core.Module.TupleDispatch.Element := [atom "1", .int 2, .int 3, atom "4", .int 5]
#guard verifyIndex pythonSource none 5 [listCell 0 contents, listCell 1 contents]
  [("x", flatListCell 0 [1, 2, 3, 4, 5])] [] true indexOnlySpace
""", {"x": ["1", 2, 3, "4", 5]})
    yield Case("unchanged protected store pin", pins["testlists11.py"], """
private def contents : List Core.Module.TupleDispatch.Element := [atom "1", .int 2, .int 3, atom "4", .int 5]
#guard verifyIndex pythonSource none 6 [listCell 0 contents, listCell 1 contents]
  [("x", flatListCell 0 [1, 2, 3, 4, 5]), ("y", .int 5)] [] true indexOnlySpace
#guard verifyIndex pythonSource (some (.nameError "IndexError")) 5 [listCell 0 contents, listCell 1 contents]
  [("x", flatListCell 0 [1, 2, 3, 4, 5])] ["y"] true noSpace
#guard verifyIndex pythonSource (some (.nameError "IndexError")) 5 [listCell 0 contents, listCell 1 contents]
  [("x", flatListCell 0 [1, 2, 3, 4, 5])] ["y"] true Seeded.legacySeed
""", {"x": ["1", 2, 3, "4", 5], "y": 5})
    yield Case("unchanged nested cleanup and inactive raise pin", pins["testtry10.py"], """
#guard verifyIndex pythonSource none 0 [] [("x", .int 11), ("y", .int 12)] [] true runtimeSpace
""", {"x": 11, "y": 12})
    yield Case("unchanged nested handler lookup error pin", pins["testtry7.py"], """
#guard verifyIndex pythonSource none 0 [] [("x", .int 9)] [] true nameSpace
""", {"x": 9})
    yield Case("unchanged syntax error class remains unbound", pins["testtry3.py"], """
#guard verifyIndex pythonSource (some (.nameError "SyntaxError")) 0 [] [("x", .int 7)] ["y"] true runtimeSpace
""", {"x": 7, "y": 8})
    yield Case("unchanged super callable remains unbound", pins["testsuper2.py"], """
#guard verifyIndex pythonSource (some (.nameError "super")) 1 [] [] ["x"] true typeSpace
""", {"x": 5})
    yield Case("unchanged nested exception pin", pins["nested.py"], """
#guard verifyIndex pythonSource none 3 []
  [("hit_finally", .bool true), ("hit_inner_except", .bool true), ("hit_inner_finally", .bool true)]
  [] true (nestedHandlers false) 3
""", {"hit_finally": True, "hit_inner_except": True, "hit_inner_finally": True})
    yield Case("unchanged nested else exception pin", pins["nested-else.py"], """
#guard verifyIndex pythonSource none 5 []
  [("hit_else", .bool false), ("hit_finally", .bool true), ("hit_except", .bool true),
   ("hit_inner_except", .bool false), ("hit_inner_else", .bool true)] [] true (nestedHandlers true) 5
""", {"hit_else": False, "hit_finally": True, "hit_except": True,
      "hit_inner_except": False, "hit_inner_else": True})
    yield Case("reached RHS effect and earlier aliased write", """\
d = {1: 2}
a = [1]
alias = a
try:
    alias[0] = 7
    alias[4] = d.clear()
except IndexError:
    handled = 1
""", """
#guard verifyIndex pythonSource none 3 [.dictionaryData [], flatListCell 1 [7]]
  [("a", flatListCell 1 [1]), ("alias", flatListCell 1 [1]), ("handled", .int 1)] [] true indexOnlySpace 1
""", {"a": [7], "alias": [7], "d": {}, "handled": 1})
    yield Case("protected lookup order and mismatched handler", """\
d = {1: 2}
try:
    missing_receiver[missing_key] = d.clear()
except IndexError:
    late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing_receiver")) 1 [.dictionaryData []]
  [] ["late"] true indexOnlySpace 1
""", {"d": {}}, (NameError, "name 'missing_receiver' is not defined"), ("late",))
    yield Case("nested body inherits the outer exception", """\
a = [1]
try:
    a[5] = 2
except IndexError:
    try:
        raise
    except IndexError:
        a[0] = 7
after = 1
""", """
#guard verifyIndex pythonSource none 3 [flatListCell 0 [7]]
  [("a", flatListCell 0 [1]), ("after", .int 1)] [] true indexOnlySpace
""", {"a": [7], "after": 1})
    yield Case("return from nested handler restores the outer exception", """\
a = [1]
try:
    a[5] = 2
except IndexError as outer:
    try:
        a.extend(4)
    except TypeError as inner:
        a[0] = 6
    raise
late = 1
""", """
#guard verifyIndex pythonSource (some (indexError "list assignment index out of range")) 4
  [flatListCell 0 [6]] [("a", flatListCell 0 [1])] ["outer", "inner", "late"] true indexSpace
""", {"a": [6]}, (IndexError, "list assignment index out of range"), ("outer", "inner", "late"))
    yield Case("unmatched inner failure runs cleanup and propagates", """\
a = [1]
d = {1: 2}
try:
    a[5] = 2
except IndexError as outer:
    try:
        a[9223372036854775808] = d.clear()
    except TypeError:
        bad = 1
    finally:
        a[0] = 9
late = 1
""", """
#guard verifyIndex pythonSource (some (indexError "cannot fit 'int' into an index-sized integer")) 4
  [flatListCell 0 [9], .dictionaryData []] [("a", flatListCell 0 [1])] ["outer", "bad", "late"] true indexSpace 1
""", {"a": [9], "d": {}}, (IndexError, "cannot fit 'int' into an index-sized integer"), ("outer", "bad", "late"))
    yield Case("second nested try stays outside the profile", """\
a = [1]
try:
    try:
        try:
            a[0] = 2
        finally:
            pass
    finally:
        pass
finally:
    pass
""", """
#guard notAdmitted pythonSource
""", {"a": [2]})
    yield Case("fresh bindings and aliased self-extension", """\
a = [1, 2]
alias = a
a = [1, 2]
alias.extend(alias)
returned = alias.append("tail")
alias[-1] = 9
a[0] = 8
read = alias[-1]
assert alias == [True, 2, 1, 2, 9]
assert a == [8, 2]
""", """
#guard verifyIndex pythonSource none 9
  [flatListCell 0 [1, 2, 1, 2, 9], flatListCell 1 [8, 2],
   listCell 2 [.bool true, .int 2, .int 1, .int 2, .int 9], flatListCell 3 [8, 2]]
  [("alias", flatListCell 0 [1, 2]), ("a", flatListCell 1 [1, 2]), ("read", .int 9), ("returned", .none)] [] true noSpace
""", {"a": [8, 2], "alias": [1, 2, 1, 2, 9], "read": 9, "returned": None})
    yield Case("nested references follow child mutation after rebinding", """\
child = [2]
parent = [1]
parent.append(child)
alias = parent[-1]
child = [9]
alias.append(3)
assert parent == [True, [2, 3]]
fresh = [1, [2, 3]]
view = fresh[1]
view[0] = 7
assert fresh == [1, [7, 3]]
assert parent == [1, [2, 3]]
""", """
#guard verifyIndex pythonSource none 12 []
  [("alias", flatListCell 0 [2]), ("parent", flatListCell 1 [1]), ("child", flatListCell 2 [9]),
   ("fresh", flatListCell 6 []), ("view", flatListCell 5 [2, 3])] [] false noSpace
""", {"parent": [1, [2, 3]], "alias": [2, 3], "child": [9], "fresh": [1, [7, 3]], "view": [7, 3]})
    yield Case("different reached child contents fail equality", """\
x = [[1]]
child = x[0]
child.append(2)
assert x == [[1]]
late = 1
""", """
#guard verifyIndex pythonSource (some .assertionError) 4
  [flatListCell 0 [1, 2], .nestedListData ⟨1, []⟩ [.list ⟨0, [.int 1]⟩],
   flatListCell 2 [1], .nestedListData ⟨3, []⟩ [.list ⟨2, [.int 1]⟩]]
  [("x", flatListCell 1 []), ("child", flatListCell 0 [1])] ["late"] true noSpace
""", {"x": [[1, 2]], "child": [1, 2]}, (AssertionError, ""), ("late",))
    yield Case("nested display failure preserves earlier allocation and write", """\
a = [1]
a.append(2)
value = [[], missing]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 3
  [flatListCell 0 [1, 2], flatListCell 1 []] [("a", flatListCell 0 [1])] ["value", "late"] true noSpace
""", {"a": [1, 2]}, (NameError, "name 'missing' is not defined"), ("value", "late"))
    yield Case("failed element skips later child allocation", """\
value = [missing, []]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [] [] ["value", "late"] true noSpace
""", {}, (NameError, "name 'missing' is not defined"), ("value", "late"))
    yield Case("receiver failure skips append child allocation", """\
missing.append([])
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [] [] ["late"] true noSpace
""", {}, (NameError, "name 'missing' is not defined"), ("late",))
    yield Case("cycle outside the admitted operation", """\
a = []
a.append(a)
""", """
#guard cycleUnsupported pythonSource
""", {})
    yield Case("stock extend rejects scalar and retains prior write", """\
a = [1]
alias = a
alias.append(2)
a.extend(5)
late = 1
""", """
private def failure := Core.Closure.Class.typeError "'int' object is not iterable"
#guard verifyIndex pythonSource (some failure) 3 [flatListCell 0 [1, 2]]
  [("a", flatListCell 0 [1]), ("alias", flatListCell 0 [1])] ["late"] true noSpace
""", {"a": [1, 2], "alias": [1, 2]}, (TypeError, "'int' object is not iterable"), ("late",))
    yield Case("failed store keeps earlier write", """\
a = [1]
a[0] = 3
a[-2] = 4
late = 1
""", """
#guard verifyIndex pythonSource (some (indexError "list assignment index out of range")) 3
  [flatListCell 0 [3]] [("a", flatListCell 0 [1])] ["late"] true noSpace
""", {"a": [3]}, (IndexError, "list assignment index out of range"), ("late",))
    yield Case("store RHS lookup precedes receiver and index", """\
a = [1]
missing_receiver[missing_key] = missing_rhs
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing_rhs")) 2
  [flatListCell 0 [1]] [("a", flatListCell 0 [1])] ["late"] true noSpace
""", {"a": [1]}, (NameError, "name 'missing_rhs' is not defined"), ("late",))
    yield Case("list binding reads elements in order", """\
x = [1]
x = [first, second]
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "first")) 2
  [flatListCell 0 [1]] [("x", flatListCell 0 [1])] ["late"] true noSpace
""", {"x": [1]}, (NameError, "name 'first' is not defined"), ("late",))
    yield Case("method receiver lookup precedes argument", """\
missing_receiver.extend(missing_arg)
late = 1
""", """
#guard verifyIndex pythonSource (some (.nameError "missing_receiver")) 1
  [] [] ["late"] true noSpace
""", {}, (NameError, "name 'missing_receiver' is not defined"), ("late",))


CLASS_SUPPLEMENTS = {
    "unchanged extend pin": ("TypeError",),
    "protected indexed store": ("IndexError",),
    "unchanged protected store pin": ("IndexError",),
    "unchanged nested cleanup and inactive raise pin": ("RuntimeError",),
    "unchanged nested handler lookup error pin": ("NameError",),
    "unchanged syntax error class remains unbound": ("RuntimeError",),
    "unchanged super callable remains unbound": ("TypeError",),
    "unchanged nested exception pin": ("Exception",),
    "unchanged nested else exception pin": ("Exception",),
    "reached RHS effect and earlier aliased write": ("IndexError",),
    "protected lookup order and mismatched handler": ("IndexError",),
    "nested body inherits the outer exception": ("IndexError",),
    "return from nested handler restores the outer exception": ("IndexError", "TypeError"),
    "unmatched inner failure runs cleanup and propagates": ("IndexError", "TypeError"),
}


HELPER_SUPPLEMENTS = {
    "unchanged simple append pin": ("___assertEqual",),
    "unchanged simple extend pin": ("___assertEqual",),
    "unchanged nested exception pin": ("___assertTrue",),
    "unchanged nested else exception pin": ("___assertTrue", "___assertFalse"),
}


def audit(case, helpers):
    helper_names = HELPER_SUPPLEMENTS.get(case.label, ())
    class_names = CLASS_SUPPLEMENTS.get(case.label, ())
    placements = ("builtin", "preamble") if class_names or helper_names else ("stock",)
    for placement in placements:
        stock = vars(builtins).copy()
        namespace = {"__builtins__": stock}
        if placement == "preamble":
            for name in class_names:
                namespace[name] = stock.pop(name)
        reached_bindings = namespace if placement == "preamble" else stock
        reached_bindings.update((name, helpers[name]) for name in helper_names)
        observed = None
        try:
            exec(compile(case.source, case.label, "exec"), namespace)
        except Exception as error:
            observed = type(error), str(error)
        assert observed == case.error, (case.label, placement, observed, case.error)
        for name, expected in case.bindings.items():
            value = namespace[name]
            assert type(value) is type(expected) and value == expected, (case.label, name, value)
        assert all(name not in namespace for name in case.absent), (case.label, namespace.keys())
        if case.label == "fresh bindings and aliased self-extension":
            assert namespace["a"] is not namespace["alias"]
        elif case.label == "nested references follow child mutation after rebinding":
            assert namespace["parent"][1] is namespace["alias"]
            assert namespace["alias"] is not namespace["child"]
            assert namespace["fresh"][1] is namespace["view"] and namespace["view"] is not namespace["alias"]
        elif case.label == "reached RHS effect and earlier aliased write":
            assert namespace["a"] is namespace["alias"]
        elif case.label == "cycle outside the admitted operation":
            assert namespace["a"][0] is namespace["a"]
        elif case.label == "stock extend rejects scalar and retains prior write":
            assert namespace["a"] is namespace["alias"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    root = "tests/python/programs/original"
    pins = {}
    for name, digest in PINS.items():
        if name.startswith(("testlists", "testtry", "testsuper")):
            directory = "k-python/programs"
        elif name.startswith("nested"):
            directory = "lambda-py/python-reference/exceptions"
        else:
            directory = "lambda-py/python-reference/lists"
        pins[name] = STOCK["SUITE"]["pinned_source"](args.upstream, f"{root}/{directory}/{name}", digest)
    helpers = INDEX["SUPPORT"]["helpers"](args.upstream, ("___assertEqual", "___assertTrue", "___assertFalse"))
    suite = list(cases(pins))
    for case in suite:
        audit(case, helpers)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            fixture, fixture.with_suffix(".lean"), [(case.source, case.lean) for case in suite], LEAN,
            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS,
                      "supplements": {"testlists9.py": ["TypeError"], "simple-append.py": ["___assertEqual"],
                                      "simple-extend.py": ["___assertEqual"], "testlists11.py": ["IndexError"],
                                      "testtry10.py": ["RuntimeError"], "testtry7.py": ["NameError"],
                                      "nested.py": ["Exception", "___assertTrue"],
                                      "nested-else.py": ["Exception", "___assertTrue", "___assertFalse"]},
                      "additional_cutoffs": {"testtry3.py": "SyntaxError", "testsuper2.py": "super"},
                      "checks": [case.label for case in suite]}))


if __name__ == "__main__":
    main()

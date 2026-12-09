module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.DictionaryConstructorChecks

open Lists Functions Modules

-- Exact calls from pinned builtins.star:86–89 and dict.star:48,61,217,
-- extracted from the test assertions and wrapped only in out assignments.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_pairs", "out = dict([(1, 2), (3, 4)])\n", "shared", some "{1: 2, 3: 4}", none, "", none⟩,
  ⟨"corpus_keywords", "out = dict([(1, 2), (3, 4)], foo=\"bar\")\n",
    "shared", some "{1: 2, 3: 4, \"foo\": \"bar\"}", none, "", none⟩,
  ⟨"corpus_mapping", "out = dict({1:2, 3:4})\n", "shared", some "{1: 2, 3: 4}", none, "", none⟩,
  ⟨"corpus_items", "out = dict({1:2, 3:4}.items())\n", "shared", some "{1: 2, 3: 4}", none, "", none⟩,
  ⟨"corpus_order", "out = dict([(\"b\", 0), (\"a\", 1), (\"b\", 2), (\"c\", 3)]).keys()\n",
    "shared", some "[\"b\", \"a\", \"c\"]", none, "", none⟩,
  ⟨"corpus_duplicate", "out = dict({'a': 2, 'b': 3}, a=4, **dict(a=5))\n",
    "shared", none, none, "dict: duplicate keyword arg: \"a\"", none⟩,
  ⟨"corpus_bad_source", "out = dict(None)\n", "shared", none, none, "dict: got NoneType, want iterable", none⟩,
  ⟨"inventory", r#"rows = [("copper", [5]), ("iron", [2]), ("zinc", [3])]
inventory = dict(rows)
published = dict(inventory, iron=[8])
inventory["copper"].append(7)
inventory["extra"] = [1]
out = (published.items(), inventory.keys())
"#, "shared", some "([(\"copper\", [5, 7]), (\"iron\", [8]), (\"zinc\", [3])], [\"copper\", \"iron\", \"zinc\", \"extra\"])", none, "", none⟩,
  ⟨"fresh_empty", r#"a = dict()
b = dict()
a["name"] = 1
out = (a, b)
"#, "shared", some "({\"name\": 1}, {})", none, "", none⟩,
  ⟨"mapping_keywords", "out = dict(**{\"z\": 1, \"a\": 2},).items()\n",
    "shared", some "[(\"z\", 1), (\"a\", 2)]", none, "", none⟩,
  ⟨"pair_cursors", "out = dict([range(2), \"az\".elems(), {\"left\": 1, \"right\": 2}])\n",
    "shared", some "{0: 1, \"a\": \"z\", \"left\": \"right\"}", none, "", none⟩,
  ⟨"numeric_representatives", "out = dict([(2.0, \"old\"), (2, \"new\"), (True, \"bool\"), (1, \"int\")]).items()\n",
    "shared", some "[(2.0, \"new\"), (True, \"bool\"), (1, \"int\")]", none, "", none⟩,
  ⟨"copy_inside_guard", r#"source = {"a": [1]}
events = []
def copy():
    for name in source:
        dst = dict(source)
        dst["b"] = 2
        events.append(dst)
    source["c"] = 3
    return source
out = copy()
"#, "shared", some "{\"a\": [1], \"c\": 3}", some "[{\"a\": [1], \"b\": 2}]", "", none⟩,
  ⟨"lexical_alias", r#"build = dict
def apply(dict): return dict(7)
out = (build(*[[["a", 1]]], **{"b": 2}), apply(lambda x: x+1))
"#, "shared", some "({\"a\": 1, \"b\": 2}, 8)", none, "", none⟩,
  ⟨"arity_before_source", r#"events = []
def mark(x): events.append(x); return x
out = dict(mark(None), mark(5), z=mark(7))
"#, "shared", none, some "[None, 5, 7]", "dict: got 2 arguments, want at most 1", none⟩,
  ⟨"row_before_duplicate", r#"events = []
def mark(x): events.append(x); return x
out = dict(mark([["first", 1], ["short"], 27]), a=mark(8), **{"a": mark(9)})
"#, "shared", none, some "[[[\"first\", 1], [\"short\"], 27], 8, 9]", "dict: dictionary update sequence element #1 has length 1, want 2", none⟩,
  ⟨"hash_before_later_row", "out = dict([['ok', 1], [[], 2], 27])\n",
    "shared", none, none, "dict: unhashable type: list", none⟩,
  ⟨"lazy_outer_fault", "out = dict(range(2147483647))\n",
    "shared", none, none, "dict: dictionary update sequence element #0 is not iterable (int)", none⟩,
  ⟨"lazy_inner_fault", "out = dict([range(2147483647)])\n",
    "shared", none, none, "dict: dictionary update sequence element #0 has length 2147483647, want 2", none⟩,
  ⟨"wider_bytes_key", "out = dict([(bytes(\"x\"), 1)])\n",
    "shared", some "{b\"x\": 1}", none, "", none⟩,
  ⟨"invalid", "out = dict(a=1, [])\n",
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  if let some expected := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == expected
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 81)
  let caller : State := ({ iterators := [91, 92, 91] } : State).write scratch sentinel
  let (state, err) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let matched := match fixture.name, err with
    | "corpus_duplicate", some (.runtime (.multipleArgumentValues "a")) => true
    | "corpus_bad_source", some (.runtime (.builtinType .dict (.scalar .none))) => true
    | "arity_before_source", some (.runtime (.builtinArity .dict 0 1 2)) => true
    | "row_before_duplicate", some (.runtime (.dictionaryUpdatePairLength 1 1)) => true
    | "hash_before_later_row", some (.runtime (.unhashableKey (.list _))) => true
    | "lazy_outer_fault", some (.runtime (.dictionaryUpdatePairType 0 (.scalar (.int 0)))) => true
    | "lazy_inner_fault", some (.runtime (.dictionaryUpdatePairLength 0 2147483647)) => true
    | _, none => fixture.goError.isEmpty
    | _, _ => false
  let outOK := if fixture.name == "wider_bytes_key" then
      match reached.bindingValue (globalSlot "out") with
      | .ok (.dict address) => decide ((Comparison.dictionaryEntries reached.heap address).toOption = some
          [⟨.bytes #[120], [.binary #[120]], .scalar (.int 1)⟩])
      | _ => false
    else render reached "out" == fixture.result
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && outOK

#guard fixtures.all check

-- Inspect the exact primitive boundary before module cleanup. On failure
-- neither the private table nor a pair/source guard escapes. On success a
-- frozen source remains frozen while the copied table is fresh and mutable.
#guard (Id.run do
  let int := fun n => Lists.Value.scalar (.int n)
  let row : Entry := ⟨.string "a", [.string "a"], int 1⟩
  let state : State := { heap := #[⟨.list [.list 1, .list 2], false⟩, ⟨.list [.string "a", int 1], false⟩,
    ⟨.list [int 42], false⟩, ⟨.dict [row], true⟩], iterators := [0, 91, 0] }
  let .error (.dictionaryUpdatePairLength 1 1) failed :=
    Builtins.invoke .dict ⟨[.list 0], [("a", int 5)]⟩ state | return false
  let .error (.multipleArgumentValues "a") repeated :=
    Builtins.invoke .dict ⟨[.dict 3], [("a", int 8), ("a", int 9)]⟩ state | return false
  let .ok (.dict 4) copied := Builtins.invoke .dict ⟨[.dict 3], []⟩ state | return false
  return failed.iterators == state.iterators && repeated.iterators == state.iterators && copied.iterators == state.iterators &&
    decide (failed.heap = state.heap ∧ repeated.heap = state.heap ∧ copied.heap = state.heap.push ⟨.dict [row], false⟩))

end Silmaril.Languages.Starlark.Frontend.Module.DictionaryConstructorChecks

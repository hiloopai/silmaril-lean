module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SortedChecks

open Lists Functions Modules

-- Exact sorted calls from pinned builtins.star:55–60, 66 and 74, without
-- the host assertions, plus standalone success and failure controls.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"active", r#"a = [2, 1]
events = []
def work():
    for element in a:
        events.append(sorted(a))
        a.append(3)
out = work()
"#,
    "shared", none, some "[[1, 2]]", "append: cannot append to list during iteration", none⟩,
  ⟨"comparison_effects", r#"events = []
def mark(x): events.append(x); return x
out = sorted(mark([2, None, 1, "z"]), reverse=mark(False))
"#,
    "shared", none, some "[[2, None, 1, \"z\"], False]", "string < int not implemented", none⟩,
  ⟨"comparison_reverse", "out = sorted([1, \"one\"], reverse=True)\n",
    "shared", none, none, "int < string not implemented", none⟩,
  ⟨"corpus_comparison", "out = sorted([1, 2, None, 3])\n",
    "shared", none, none, "int < NoneType not implemented", none⟩,
  ⟨"corpus_int", "out = sorted([42, 123, 3])\n",
    "shared", some "[3, 42, 123]", none, "", none⟩,
  ⟨"corpus_iterable", "out = sorted(1)\n",
    "shared", none, none, "sorted: for parameter iterable: got int, want iterable", none⟩,
  ⟨"corpus_key_type", "out = sorted([1, 2, 3], key=None)\n",
    "shared", none, none, "sorted: for parameter \"key\": got NoneType, want callable", none⟩,
  ⟨"corpus_mixed", "out = sorted([1, \"one\"])\n",
    "shared", none, none, "string < int not implemented", none⟩,
  ⟨"corpus_reverse", "out = sorted([42, 123, 3], reverse=True)\n",
    "shared", some "[123, 42, 3]", none, "", none⟩,
  ⟨"corpus_reverse_string", "out = sorted([\"wiz\", \"foo\", \"bar\"], reverse=True)\n",
    "shared", some "[\"wiz\", \"foo\", \"bar\"]", none, "", none⟩,
  ⟨"corpus_string", "out = sorted([\"wiz\", \"foo\", \"bar\"])\n",
    "shared", some "[\"bar\", \"foo\", \"wiz\"]", none, "", none⟩,
  ⟨"duplicate", "out = sorted([], iterable=[1])\n",
    "shared", none, none, "sorted: got multiple values for keyword argument \"iterable\"", none⟩,
  ⟨"empty_single", r#"a = sorted([])
b = sorted(())
a.append(7)
out = (a, b, sorted([None]), sorted("cba".elems()))
"#,
    "shared", some "([7], [], [None], [\"a\", \"b\", \"c\"])", none, "", none⟩,
  ⟨"invalid", "out = sorted(reverse=True, [1])\n",
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩,
  ⟨"iterable_priority", "out = sorted(1, key=None, reverse=1, bogus=True)\n",
    "shared", none, none, "sorted: for parameter iterable: got int, want iterable", none⟩,
  ⟨"key_calls", r#"events = []
def key(x): events.append(x); return x % 2
out = sorted([3, 1, 2, 4], key, True)
"#,
    "shared", some "[3, 1, 2, 4]", some "[3, 1, 2, 4]", "", none⟩,
  ⟨"key_compare_failure", r#"events = []
def key(x): events.append(x); return x
out = sorted([2, None, 3], key=key)
"#,
    "shared", none, some "[2, None, 3]", "int < NoneType not implemented", none⟩,
  ⟨"key_failure", r#"events = []
def key(x):
    events.append(x)
    return 1 // x
out = sorted([2, 0, 3], key=key)
"#,
    "shared", none, some "[2, 0]", "floored division by zero", none⟩,
  ⟨"key_guard", r#"a = [3, 1, 2]
events = []
def key(x):
    events.append(x)
    a.append(9)
    return x
out = sorted(a, key=key)
"#,
    "shared", none, some "[3]", "append: cannot append to list during iteration", none⟩,
  ⟨"key_operand_effect", r#"events = []
def remember(k): events.append(9); return k
out = sorted([], key=remember(len))
"#,
    "shared", some "[]", some "[9]", "", none⟩,
  ⟨"key_priority", "out = sorted([1], key=None, reverse=1)\n",
    "shared", none, none, "sorted: for parameter \"key\": got NoneType, want callable", none⟩,
  ⟨"key_reverse_priority", "out = sorted([1], key=len, reverse=1)\n",
    "shared", none, none, "sorted: for parameter \"reverse\": got int, want bool", none⟩,
  ⟨"key_ties", "out = (sorted([\"two\", \"three\", \"four\"], key=len), sorted([\"two\", \"three\", \"four\"], key=len, reverse=True))\n",
    "shared", some "([\"two\", \"four\", \"three\"], [\"three\", \"four\", \"two\"])", none, "", none⟩,
  ⟨"limit", r#"rows = sorted(range(40, 0, -2))
out = (len(rows), rows[0], rows[-1])
"#,
    "shared", some "(20, 2, 40)", none, "", none⟩,
  ⟨"missing", "out = sorted(reverse=True)\n",
    "shared", none, none, "sorted: missing argument for iterable", none⟩,
  ⟨"named_spread", r#"order = sorted
def apply(sorted): return sorted(4)
out = (apply(lambda x: x+1), order(**{"reverse": True, "iterable": range(4)}))
"#,
    "shared", some "(5, [3, 2, 1, 0])", none, "", none⟩,
  ⟨"numeric_ties", "out = (sorted([2.0, 1, 2, 1.0]), sorted([2.0, 1, 2, 1.0], reverse=True))\n",
    "shared", some "([1, 1.0, 2.0, 2], [2.0, 2, 1, 1.0])", none, "", none⟩,
  ⟨"over_limit", r#"events = []
def mark(x): events.append(x); return x
rows = sorted(range(mark(21)))
out = len(rows)
"#,
    "wider", some "21", some "[21]", "", none⟩,
  ⟨"overflow_priority", r#"events = []
def mark(x): events.append(x); return x
out = sorted(mark(0), mark(None), mark(2), mark(3), bogus=mark(4))
"#,
    "shared", none, some "[0, None, 2, 3, 4]", "sorted: got 4 arguments, want at most 3", none⟩,
  ⟨"reverse_ties", r#"a = [2]
b = [2]
c = [1]
xs = [a, c, b]
y = sorted(xs, reverse=True)
z = sorted(xs)
a.append(7)
y.pop()
out = (xs, y, z)
"#,
    "shared", some "([[2, 7], [1], [2]], [[2, 7], [2]], [[1], [2, 7], [2]])", none, "", none⟩,
  ⟨"reverse_type", "out = sorted([1], reverse=1)\n",
    "shared", none, none, "sorted: for parameter \"reverse\": got int, want bool", none⟩,
  ⟨"unknown", "out = sorted(bogus=True)\n",
    "shared", none, none, "sorted: unexpected keyword argument \"bogus\"", none⟩,
  ⟨"useful", r#"def inventory(by_name):
    return [(name, by_name[name]) for name in sorted(by_name)]
out = inventory({"zinc": 3, "copper": 5, "iron": 2})
"#,
    "shared", some "[(\"copper\", 5), (\"iron\", 2), (\"zinc\", 3)]", none, "", none⟩]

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
  let caller : State := ({ iterators := [91] } : State).write scratch sentinel
  let (state, err) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let matched := match fixture.name, err with
    | "corpus_comparison", some (.runtime (.comparisonType (.scalar (.int 3)) (.scalar .none))) => true
    | "corpus_mixed", some (.runtime (.comparisonType (.string "one") (.scalar (.int 1)))) => true
    | "comparison_reverse", some (.runtime (.comparisonType (.scalar (.int 1)) (.string "one"))) => true
    | "comparison_effects", some (.runtime (.comparisonType (.string "z") (.scalar (.int 1)))) => true
    | "corpus_iterable", some (.runtime (.builtinType .sorted (.scalar (.int 1))))
    | "iterable_priority", some (.runtime (.builtinType .sorted (.scalar (.int 1)))) => true
    | "corpus_key_type", some (.runtime (.sortedKeyType (.scalar .none)))
    | "key_priority", some (.runtime (.sortedKeyType (.scalar .none))) => true
    | "reverse_type", some (.runtime (.sortedReverseType (.scalar (.int 1))))
    | "key_reverse_priority", some (.runtime (.sortedReverseType (.scalar (.int 1)))) => true
    | "overflow_priority", some (.runtime (.builtinArity .sorted 1 3 4)) => true
    | "duplicate", some (.runtime (.multipleArgumentValues "iterable")) => true
    | "unknown", some (.runtime (.unexpectedKeyword "bogus")) => true
    | "missing", some (.runtime (.missingArguments ["iterable"])) => true
    | "key_compare_failure", some (.runtime (.comparisonType (.scalar (.int 3)) (.scalar .none))) => true
    | "key_failure", some (.runtime (.scalarOperation (.zeroDivisor .floorDiv))) => true
    | "active", some (.runtime (.activeIteration address))
    | "key_guard", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "a")).toOption == some (.list address)
    | "over_limit", some (.runtime (.sortedWorkLimit 21)) =>
      (reached.bindingValue (globalSlot "rows")).toOption.isNone
    | _, none => fixture.goError.isEmpty && fixture.category == "shared"
    | _, _ => false
  let result := if fixture.category == "wider" then none else fixture.result
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == result

#guard fixtures.all check

#guard Builtin.resolve "sorted" == some .sorted && (Builtin.resolve "set").isNone

-- Inspect builtin exits before enclosing call/module cleanup could hide an
-- iterator leak. A bad comparison loses to the limit on a longer cursor.
#guard (Id.run do
  let int := fun n => Lists.Value.scalar (.int n)
  let state : State := { heap := #[⟨.list [int 2, int 1], false⟩,
    ⟨.list [int 2, .scalar .none, int 1, .string "z"], false⟩,
    ⟨.list (List.replicate 20 (int 1) ++ [.scalar .none]), false⟩], iterators := [0, 91, 0] }
  let .ok (.list 3) reached := Builtins.invoke .sorted ⟨[.list 0], []⟩ state | return false
  let .error (.comparisonType (.string "z") (.scalar (.int 1))) failed :=
    Builtins.invoke .sorted ⟨[.list 1], []⟩ state | return false
  let .error (.sortedWorkLimit 21) stopped := Builtins.invoke .sorted ⟨[.list 2], []⟩ state | return false
  let .error .sortedKeyUnsupported noKey := Builtins.invoke .sorted ⟨[.list 8, .builtin .len], []⟩ state | return false
  let .error (.danglingAddress 8) unread := Builtins.invoke .sorted ⟨[.list 8], []⟩ state | return false
  return reached.iterators == state.iterators && decide (reached.heap = state.heap.push ⟨.list [int 1, int 2], false⟩) &&
    [failed, stopped, noKey, unread].all fun next => next.iterators == state.iterators && decide (next.heap = state.heap))

end Silmaril.Languages.Starlark.Frontend.Module.SortedChecks

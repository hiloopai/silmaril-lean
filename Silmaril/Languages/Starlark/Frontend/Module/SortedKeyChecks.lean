module

public import Silmaril.Languages.Starlark.Frontend.Module.SortedChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Expressions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SortedKeyChecks

open Lists Functions Modules

-- Calls extracted from pinned builtins.star:62,64,69, wrapped as out
-- assignments. The pairs setup is the exact assignment on line 68.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_len", "out = sorted([\"two\", \"three\", \"four\"], key=len)\n",
    "shared", some "[\"two\", \"four\", \"three\"]", none, "", none⟩,
  ⟨"corpus_reverse", "out = sorted([\"two\", \"three\", \"four\"], key=len, reverse=True)\n",
    "shared", some "[\"three\", \"four\", \"two\"]", none, "", none⟩,
  ⟨"corpus_pairs", r#"pairs = [(4, 0), (3, 1), (4, 2), (2, 3), (3, 4), (1, 5), (2, 6), (3, 7)]
out = sorted(pairs, key=lambda x: x[0])
"#, "shared", some "[(1, 5), (2, 3), (2, 6), (3, 1), (3, 4), (3, 7), (4, 0), (4, 2)]", none, "", none⟩,
  ⟨"lambda_pairs", r#"pairs = [(1, "a"), (3, "c"), (2, "b")]
out = sorted(pairs, key=lambda x: x[0])
"#, "shared", some "[(1, \"a\"), (2, \"b\"), (3, \"c\")]", none, "", none⟩,
  ⟨"identity", r#"a = [2, "first"]
b = [2, "second"]
c = [1, "third"]
xs = [a, c, b]
y = sorted(xs, key=lambda x: x[0], reverse=True)
y[0].append(7)
out = (xs, y)
"#, "shared", some "([[2, \"first\", 7], [1, \"third\"], [2, \"second\"]], [[2, \"first\", 7], [2, \"second\"], [1, \"third\"]])", none, "", none⟩,
  ⟨"live_keys", r#"box = [0]
events = []
def key(x):
    events.append(x)
    if x == 1: return box
    box[0] = 3
    return [2]
out = sorted([1, 2], key=key)
"#, "shared", some "[2, 1]", some "[1, 2]", "", none⟩,
  ⟨"late_key_fault", r#"events = []
def key(x):
    events.append(x)
    if x == 1: return None
    if x == 2: return "not an int"
    return 3 // (x - 3)
out = sorted([1, 2, 3, 4], key=key)
"#, "shared", none, some "[1, 2, 3]", "floored division by zero", none⟩,
  ⟨"last_comparison_fault", r#"events = []
def keep(x): events.append(x); return x
out = sorted([2, None, 1, "z"], reverse=False, key=keep)
"#, "shared", none, some "[2, None, 1, \"z\"]", "string < int not implemented", none⟩,
  ⟨"nested", r#"events = []
def inner(x): events.append(x); return -x
def outer(x): return sorted(x, key=inner)[0]
out = sorted([[1, 3], [1, 2]], **{"key": outer})
"#, "shared", some "[[1, 2], [1, 3]]", some "[1, 3, 1, 2]", "", none⟩,
  ⟨"builtin_sorted_as_key", "out = sorted([[3, 1], [2, 0]], key=sorted)\n",
    "shared", some "[[2, 0], [3, 1]]", none, "", none⟩,
  ⟨"recursive", r#"a = [3, 1, 2]
events = []
def key(x):
    events.append(x)
    if x == 1: return sorted(a, key=key)
    return x
out = sorted(a, key=key)
"#, "shared", none, some "[3, 1]", "function key called recursively", none⟩,
  ⟨"empty_arity", "out = sorted([], key=lambda: 1)\n", "shared", some "[]", none, "", none⟩,
  ⟨"boundary", r#"events = []
def key(x): events.append(x); return -x
rows = sorted(range(20), key=key)
out = (len(rows), rows[0], rows[-1])
"#, "shared", some "(20, 19, 0)", some "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]", "", none⟩,
  ⟨"cap_before_key_fault", r#"events = []
def mark(x): events.append(99); return x
def key(x): events.append(x); return 1 // x
out = sorted(range(mark(21)), key=key)
"#, "wider", none, some "[99, 0]", "floored division by zero", none⟩,
  ⟨"cap_after_validation", r#"events = []
def key(x): events.append(x); return x
out = sorted(range(21), key=key, reverse=1)
"#, "shared", none, some "[]", "sorted: for parameter \"reverse\": got int, want bool", none⟩,
  ⟨"invalid", "out = sorted(key=len, [\"x\"])\n",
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
  let caller : State := ({ iterators := [91] } : State).write scratch sentinel
  let (state, err) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let matched := match fixture.name, err with
    | "late_key_fault", some (.runtime (.scalarOperation (.zeroDivisor .floorDiv))) => true
    | "last_comparison_fault", some (.runtime (.comparisonType (.string "z") (.scalar (.int 1)))) => true
    | "recursive", some (.runtime (.recursiveCall 0)) => true
    | "cap_before_key_fault", some (.runtime (.sortedWorkLimit 21)) => true
    | "cap_after_validation", some (.runtime (.sortedReverseType (.scalar (.int 1)))) => true
    | _, none => fixture.goError.isEmpty && fixture.category == "shared"
    | _, _ => false
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == (if fixture.category == "wider" then some "[99]" else fixture.events) &&
    render reached "out" == fixture.result

#guard fixtures.all check

-- Test the exact builtin boundary before any wrapper could hide a leaked
-- guard. It keeps the outer duplicate, and neither fault allocates a list.
#guard (Id.run do
  let int := fun n => Lists.Value.scalar (.int n)
  let state : State := { heap := #[⟨.list [int 2, int 1], false⟩,
    ⟨.list (List.replicate 21 (int 1)), false⟩, ⟨.list [], false⟩], iterators := [0, 91, 0] }
  let run := Lowering.denoteBuiltinWith #[] [] (fun _ => throw .notCallable) .sorted
  let .error (.activeIteration 0) fault := run ⟨[.list 0, .builtin (.listAppend 0)], []⟩ state | return false
  let .error (.sortedWorkLimit 21) cutoff := run ⟨[.list 1, .builtin (.listAppend 2)], []⟩ state | return false
  let .error (.comparisonType (.scalar .none) (.scalar .none)) compare :=
    run ⟨[.list 0, .builtin (.listAppend 2)], []⟩ state | return false
  let expected := state.heap.set! 2 ⟨.list [int 2, int 1], false⟩
  return fault.iterators == state.iterators && cutoff.iterators == state.iterators && compare.iterators == state.iterators &&
    decide (fault.heap = state.heap ∧ cutoff.heap = state.heap ∧ compare.heap = expected))

end Silmaril.Languages.Starlark.Frontend.Module.SortedKeyChecks

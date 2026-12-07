module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Expressions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.ExtremumChecks

open Lists Functions Modules

-- Exact expressions from pinned builtins.star:146–148,152–154 and
-- function.star:329 placed in standalone out assignments.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_min", "out = min(5, -2, 1, 7, 3)\n", "shared", some "-2", none, "", none⟩,
  ⟨"corpus_max", "out = max(5, -2, 1, 7, 3)\n", "shared", some "7", none, "", none⟩,
  ⟨"corpus_iterable", "out = min([5, -2, 1, 7, 3])\n", "shared", some "-2", none, "", none⟩,
  ⟨"corpus_key", "out = min(5, -2, 1, 7, 3, key=lambda x: x*x)\n", "shared", some "1", none, "", none⟩,
  ⟨"corpus_not_iterable", "out = min(1)\n", "shared", none, none, "min: int value is not iterable", none⟩,
  ⟨"corpus_empty", "out = min([])\n", "shared", none, none, "min: argument is an empty sequence", none⟩,
  ⟨"corpus_keg", "out = min([], keg=1)\n", "shared", none, none,
    "min: unexpected keyword argument \"keg\" (did you mean key?)", none⟩,
  ⟨"missing_first", "out = max(key=None)\n", "shared", none, none,
    "max requires at least one positional argument", none⟩,
  ⟨"key_type_first", "out = max([], key=None)\n", "shared", none, none,
    "max: for parameter \"key\": got NoneType, want callable", none⟩,
  ⟨"maximum_direction", "out = max([1, \"z\"])\n", "shared", none, none,
    "max: string > int not implemented", none⟩,
  ⟨"minimum_direction", "out = min(1, \"z\")\n", "shared", none, none,
    "min: string < int not implemented", none⟩,
  ⟨"key_guard", r#"a = [3, 1, 2]
events = []
def key(x):
    events.append(x)
    a.append(9)
    return x
out = min(a, key=key)
"#, "shared", none, some "[3]", "append: cannot append to list during iteration", none⟩,
  ⟨"compare_before_late_key", r#"events = []
def key(x):
    events.append(x)
    if x == 1: return "first"
    return 1 // (x + 1)
out = max([1, 2, -1], key=key)
"#, "shared", none, some "[1, 2]", "max: int > string not implemented", none⟩,
  ⟨"first_tie", r#"a = [3, "first"]
b = [3, "second"]
c = [1, "third"]
picked = max([a, c, b], key=lambda x: x[0])
picked.append(9)
out = (a, b, c)
"#, "shared", some "([3, \"first\", 9], [3, \"second\"], [1, \"third\"])", none, "", none⟩,
  ⟨"plain_string", "out = max(\"ab\")\n", "shared", none, none, "max: string value is not iterable", none⟩,
  ⟨"identity_key_tie", r#"a = [1]
b = [1]
picked = min(a, b)
picked.append(7)
out = (a, b)
"#, "shared", some "([1, 7], [1])", none, "", none⟩,
  ⟨"zero_key_calls", r#"events = []
def key(x): events.append(x); return x
out = max([], key=key)
"#, "shared", none, some "[]", "max: argument is an empty sequence", none⟩,
  ⟨"one_key_call", r#"events = []
def key(x): events.append(x); return None
out = min([20], key=key)
"#, "shared", some "20", some "[20]", "", none⟩,
  ⟨"callback_fault_first", r#"events = []
def key(x):
    events.append(x)
    if x == 0: return "incomparable"
    return 1 // (x - 1)
out = min(range(2147483647), key=key)
"#, "shared", none, some "[0, 1]", "floored division by zero", none⟩,
  ⟨"live_saved_key", r#"box = [0]
events = []
def key(x):
    events.append(x)
    if x == 1: return box
    box[0] = 9
    return [2]
out = min(1, 2, key=key)
"#, "shared", some "2", some "[1, 2]", "", none⟩,
  ⟨"live_keys_not_decorated", r#"box = [9]
events = []
def key(x):
    events.append(x)
    if x == 1: return box
    if x == 2: return [5]
    box[0] = 0
    return [1]
out = max([1, 2, 3], key=key)
"#, "shared", some "3", some "[1, 2, 3]", "", none⟩,
  ⟨"dictionary_guard", r#"source = {"b": 2, "a": 1}
events = []
def key(x):
    events.append(x)
    source[x] = 9
    return x
out = min(source, key=key)
"#, "shared", none, some "[\"b\"]", "cannot insert into hash table during iteration", none⟩,
  ⟨"nested_keys", r#"events = []
def neg(x): events.append(x); return -x
def key(xs): return min(xs, key=neg)
out = max([[3, 1], [1, 8]], **{"key": key})
"#, "shared", some "[1, 8]", some "[3, 1, 1, 8]", "", none⟩,
  ⟨"builtin_as_key", "out = min([[3, 2], [5, 0]], key=max)\n", "shared", some "[3, 2]", none, "", none⟩,
  ⟨"spread_and_alias", "pick = max\ndef call(max): return max([10])\nout = (pick(*[2, 3, 1]), call(len), min({\"b\": 7, \"a\": 9}), min(\"ab\".elems()))\n",
    "shared", some "(3, 1, \"a\", \"a\")", none, "", none⟩,
  ⟨"duplicate", "out = min([], key=len, **{\"key\": None})\n", "shared", none, none,
    "min: got multiple values for keyword argument \"key\"", none⟩,
  ⟨"boundary", "out = max(range(1024), key=lambda x: -x)\n", "shared", some "0", none, "", none⟩,
  ⟨"cutoff_before_key", r#"events = []
def key(x):
    if x >= 1023: events.append(x)
    return 1 // (1024 - x)
out = max(range(1025), key=key)
"#, "wider", none, some "[1023, 1024]", "floored division by zero", none⟩,
  ⟨"invalid", "out = min(key=len, [\"x\"])\n", "invalid", none, none,
    "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩]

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
    | "corpus_not_iterable", some (.runtime (.extremumIterable .minimum (.scalar (.int 1)))) => true
    | "plain_string", some (.runtime (.extremumIterable .maximum (.string "ab"))) => true
    | "corpus_empty", some (.runtime (.extremumEmpty .minimum)) => true
    | "zero_key_calls", some (.runtime (.extremumEmpty .maximum)) => true
    | "corpus_keg", some (.runtime (.extremumUnexpectedKeyword .minimum "keg")) => true
    | "missing_first", some (.runtime (.extremumNoArguments .maximum)) => true
    | "key_type_first", some (.runtime (.extremumKeyType .maximum (.scalar .none))) => true
    | "maximum_direction", some (.runtime (.comparisonType (.string "z") (.scalar (.int 1))))
    | "minimum_direction", some (.runtime (.comparisonType (.string "z") (.scalar (.int 1)))) => true
    | "compare_before_late_key", some (.runtime (.comparisonType (.scalar (.int 0)) (.string "first"))) => true
    | "key_guard", some (.runtime (.activeIteration _))
    | "dictionary_guard", some (.runtime (.activeIteration _)) => true
    | "callback_fault_first", some (.runtime (.scalarOperation (.zeroDivisor .floorDiv))) => true
    | "cutoff_before_key", some (.runtime (.extremumWorkLimit .maximum 1024)) => true
    | "duplicate", some (.runtime (.multipleArgumentValues "key")) => true
    | _, none => fixture.goError.isEmpty && fixture.category == "shared"
    | _, _ => false
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == (if fixture.category == "wider" then some "[1023]" else fixture.events) &&
    render reached "out" == fixture.result

set_option maxRecDepth 4096 in
#guard fixtures.all check

-- Direct boundary: duplicate guards survive, exactly the reached effects
-- remain, and success returns the input address without another allocation.
#guard (Id.run do
  let int := fun n => Lists.Value.scalar (.int n)
  let state : State := { heap := #[⟨.list [int 2, int 1], false⟩, ⟨.list [], false⟩], iterators := [0, 91, 0] }
  let run := Lowering.denoteBuiltinWith #[] [] (fun _ => throw .notCallable) (.extremum .maximum)
  let .error (.activeIteration 0) fault := run ⟨[.list 0], [("key", .builtin (.listAppend 0))]⟩ state | return false
  let .error (.comparisonType (.scalar .none) (.scalar .none)) compare :=
    run ⟨[.list 0], [("key", .builtin (.listAppend 1))]⟩ state | return false
  let .ok (.list 0) chosen := run ⟨[.list 0, .list 1], [("key", .builtin .len)]⟩ state | return false
  let expected := state.heap.set! 1 ⟨.list [int 2, int 1], false⟩
  return fault.iterators == state.iterators && compare.iterators == state.iterators && chosen.iterators == state.iterators &&
    decide (fault.heap = state.heap ∧ compare.heap = expected ∧ chosen.heap = state.heap))

-- Cutoff on a mutable list: the last reached key sees the live guard, the
-- first unvisited key would fault, and the exact enclosing stack is restored.
#guard (Id.run do
  let int := fun n => Lists.Value.scalar (.int n)
  let values := List.replicate 1024 (int 1) ++ [int 0]
  let state : State := { heap := #[⟨.list values, false⟩, ⟨.list [], false⟩], iterators := [91, 0, 91] }
  let key (item : Lists.Value) : Meaning Lists.Value := fun s =>
    if s.iterators != 0 :: state.iterators || item == int 0 then .error .notCallable s
    else Outcome.resume (Builtins.invoke (.listAppend 1) ⟨[item], []⟩ s) fun _ => pure item
  let .error (.extremumWorkLimit .minimum 1024) reached := Builtins.extremumAt .minimum key (.iterable (.list 0)) state |
    return false
  return reached.iterators == state.iterators &&
    decide (reached.heap = state.heap.set! 1 ⟨.list (List.replicate 1024 (int 1)), false⟩))

end Silmaril.Languages.Starlark.Frontend.Module.ExtremumChecks

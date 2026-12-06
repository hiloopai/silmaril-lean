module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.EnumerateChecks

open Lists Functions Modules

-- The first two RHS expressions are the exact first arguments of the
-- assertions at pinned builtins.star:158–159, without the test host.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_elems", "out = enumerate(\"abc\".elems())\n", "shared",
    some "[(0, \"a\"), (1, \"b\"), (2, \"c\")]", none, "", none⟩,
  ⟨"corpus_start", "out = enumerate([False, True, None], 42)\n", "shared",
    some "[(42, False), (43, True), (44, None)]", none, "", none⟩,
  ⟨"useful", r#"def work(items):
    rows = enumerate(items, -2)
    return [(i, value) for i, value in rows]
out = work(range(5, 0, -2))
"#, "shared", some "[(-2, 5), (-1, 3), (0, 1)]", none, "", none⟩,
  ⟨"order", "out = (enumerate({\"b\": 2, \"a\": 1}), enumerate((8, 9), -3), enumerate([]))\n", "shared",
    some "([(0, \"b\"), (1, \"a\")], [(-3, 8), (-2, 9)], [])", none, "", none⟩,
  ⟨"identity", r#"xs = [[1], [2]]
a = enumerate(xs)
b = enumerate(xs)
xs.append([9])
a[0][1].append(3)
a.pop()
out = (a, b, xs)
"#, "shared", some "([(0, [1, 3])], [(0, [1, 3]), (1, [2])], [[1, 3], [2], [9]])", none, "", none⟩,
  ⟨"shadow", r#"saved = enumerate
def apply(enumerate): return enumerate(3)
out = (apply(lambda x: x + 1), saved(*[[7], 9]))
"#, "shared", some "(4, [(9, 7)])", none, "", none⟩,
  ⟨"wrap", "out = enumerate([1, 2, 3], 9223372036854775807)\n", "shared",
    some "[(9223372036854775807, 1), (-9223372036854775808, 2), (-9223372036854775807, 3)]", none, "", none⟩,
  ⟨"at_limit", r#"rows = enumerate(range(1024), -1)
out = (len(rows), rows[0], rows[-1])
"#, "shared", some "(1024, (-1, 0), (1022, 1023))", none, "", none⟩,
  ⟨"carrier_priority", r#"events = []
def mark(x): events.append(x); return x
out = enumerate(mark("no"), mark(False))
"#, "shared", none, some "[\"no\", False]", "enumerate: for parameter 1: got string, want iterable", none⟩,
  ⟨"start_overflow", "out = enumerate([], 9223372036854775808)\n", "shared", none, none,
    "enumerate: for parameter 2: 9223372036854775808 out of range (want value in signed 64-bit range)", none⟩,
  ⟨"start_type", "out = enumerate([], False)\n", "shared", none, none,
    "enumerate: for parameter 2: got bool, want int", none⟩,
  ⟨"keyword_priority", r#"events = []
def mark(x): events.append(x); return x
out = enumerate(mark(1), mark(2), mark(3), start=mark(4))
"#, "shared", none, some "[1, 2, 3, 4]", "enumerate: unexpected keyword arguments", none⟩,
  ⟨"extra", "out = enumerate(1, 2, 3)\n", "shared", none, none,
    "enumerate: got 3 arguments, want at most 2", none⟩,
  ⟨"missing", "out = enumerate()\n", "shared", none, none,
    "enumerate: got 0 arguments, want at least 1", none⟩,
  ⟨"cutoff", r#"events = []
def mark(x): events.append(x); return x
def f(): return enumerate(mark([1]), f())
out = f()
"#, "shared", none, some "[[1]]", "function f called recursively", none⟩,
  ⟨"over_limit", r#"events = []
def mark(x): events.append(x); return x
rows = enumerate(range(mark(1025)))
out = len(rows)
"#, "wider", some "1025", some "[1025]", "", none⟩,
  ⟨"corpus_zip", "out = zip([1, 2, 3])\n", "wider", some "[(1,), (2,), (3,)]", none, "", none⟩,
  ⟨"corpus_sorted", "out = sorted([42, 123, 3])\n", "wider", some "[3, 42, 123]", none, "", none⟩,
  ⟨"invalid_arguments", "out = enumerate(start=0, [1])\n", "invalid", none, none,
    "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  if let some expected := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == expected
  if fixture.name == "corpus_zip" || fixture.name == "corpus_sorted" then
    let .error (.validation (.expression (.lexical (.undefinedName name)))) := runUtf8 fixture.source.toUTF8 | return false
    return fixture.name == "corpus_" ++ name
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
    | "carrier_priority", some (.runtime (.builtinType .enumerate (.string "no"))) => true
    | "start_overflow", some (.runtime (.enumerateStartOverflow 9223372036854775808)) => true
    | "start_type", some (.runtime (.enumerateStartType (.scalar (.bool false)))) => true
    | "keyword_priority", some (.runtime (.builtinKeyword .enumerate "start")) => true
    | "extra", some (.runtime (.builtinArity .enumerate 1 2 3)) => true
    | "missing", some (.runtime (.builtinArity .enumerate 1 2 0)) => true
    | "cutoff", some (.runtime (.recursiveCall id)) =>
      (do let .function a ← (reached.bindingValue (globalSlot "f")).toOption | none
          let ⟨.function cl, _⟩ ← state.heap[a]? | none
          return cl.declaration == id).getD false
    | "over_limit", some (.runtime (.enumerateWorkLimit 1025)) =>
      (reached.bindingValue (globalSlot "rows")).toOption.isNone && render reached "out" == none
    | _, none => fixture.goError.isEmpty && fixture.category == "shared"
    | _, _ => false
  let result := if fixture.name == "over_limit" then none else fixture.result
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == result

#guard fixtures.all check

#guard Builtin.resolve "enumerate" == some .enumerate &&
  (Builtin.resolve "zip").isNone && (Builtin.resolve "sorted").isNone && (Builtin.resolve "set").isNone

-- Observe the builtin exit before a call/module boundary can hide a guard
-- leak. The original stack includes duplicate, already-active guards.
#guard (Id.run do
  let input : State := { heap := #[⟨.list [.scalar (.int 7)], false⟩], iterators := [0, 91, 0] }
  let .ok (.list 2) reached := Builtins.invoke .enumerate ⟨[.list 0], []⟩ input | return false
  let some ⟨.list [.tuple 1], false⟩ := reached.heap[2]? | return false
  let .ok row := reached.heap.tupleFields 1 | return false
  return reached.iterators == input.iterators && reached.heap.size == 3 && row == [.scalar (.int 0), .scalar (.int 7)])

#guard (Id.run do
  let input : State := { heap := #[⟨.list (List.replicate 1025 (.scalar .none)), false⟩], iterators := [0, 91, 0] }
  let .error (.enumerateWorkLimit 1025) stopped := Builtins.invoke .enumerate ⟨[.list 0], []⟩ input | return false
  let invalid := Builtins.invoke .enumerate ⟨[.list 4, .scalar (.bool false)], []⟩ input
  let .error (.enumerateStartType (.scalar (.bool false))) _ := invalid | return false
  let .error (.danglingAddress 4) _ := Builtins.invoke .enumerate ⟨[.list 4], []⟩ input | return false
  return stopped.iterators == input.iterators && decide (stopped.heap = input.heap))

end Silmaril.Languages.Starlark.Frontend.Module.EnumerateChecks

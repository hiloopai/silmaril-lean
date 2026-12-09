module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.ZipChecks

open Lists Functions Modules

-- Exact RHS call expressions from pinned builtins.star:162, 164, 166–168,
-- without the test-host assertion. The path program uses the loop header
-- from paths.star:192 with a self-contained body and inputs.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_zero", "out = zip()\n", "shared", some "[]", none, "", none⟩,
  ⟨"corpus_unary", "out = zip([1, 2, 3])\n", "shared", some "[(1,), (2,), (3,)]", none, "", none⟩,
  ⟨"corpus_elems", r#"out = zip("abc".elems(),
              list("def".elems()),
              "hijk".elems())
"#, "shared", some "[(\"a\", \"d\", \"h\"), (\"b\", \"e\", \"i\"), (\"c\", \"f\", \"j\")]", none, "", none⟩,
  ⟨"useful", r#"def pair_paths(ancestors, segments):
    out = []
    for ancestor_segment, segment in zip(ancestors, segments):
        out.append(ancestor_segment + "/" + segment)
    return out
out = pair_paths(["src", "test"], ["main", "unit", "tail"])
"#, "shared", some "[\"src/main\", \"test/unit\"]", none, "", none⟩,
  ⟨"empty", r#"out = (zip([]), zip("".elems()), zip(range(2147483647), []), zip([], range(2147483647)))
"#, "shared", some "([], [], [], [])", none, "", none⟩,
  ⟨"order", r#"out = zip({"b": 0, "a": 1, "c": 2}, (8, 9), range(5, 0, -2), "xyz".elems())
"#, "shared", some "[(\"b\", 8, 5, \"x\"), (\"a\", 9, 3, \"y\")]", none, "", none⟩,
  ⟨"short", r#"out = (zip(range(2147483647), [7]), zip([7], range(2147483647)), zip(range(2147483647), [7, 9], [2, 4, 6]))
"#, "shared", some "([(0, 7)], [(7, 0)], [(0, 7, 2), (1, 9, 4)])", none, "", none⟩,
  ⟨"list_tail", r#"tail = list(range(2048))
out = (zip(tail, [9]), zip([], tail), zip([9], tail))
"#, "shared", some "([(0, 9)], [], [(9, 0)])", none, "", none⟩,
  ⟨"limit", r#"rows = zip(range(2147483647), range(1024))
out = (len(rows), rows[0], rows[-1])
"#, "shared", some "(1024, (0, 0), (1023, 1023))", none, "", none⟩,
  ⟨"over_limit", r#"events = []
def mark(x): events.append(x); return x
rows = zip(range(2147483647), range(mark(1025)))
out = len(rows)
"#, "wider", some "1025", some "[1025]", "", none⟩,
  ⟨"identity", r#"a = [[1], [2]]
b = zip(a, a)
c = zip(a, a)
a.append([9])
b[0][0].append(3)
b.pop()
out = (b, c, a)
"#, "shared", some "([([1, 3], [1, 3])], [([1, 3], [1, 3]), ([2], [2])], [[1, 3], [2], [9]])", none, "", none⟩,
  ⟨"empty_identity", r#"a = zip()
b = zip([])
a.append(7)
out = (a, b)
"#, "shared", some "([7], [])", none, "", none⟩,
  ⟨"empty_invalid", r#"events = []
a = []
def mark(x): events.append(x); return x
out = zip(a, mark(False), mark(3))
"#, "shared", none, some "[False, 3]", "zip: argument #2 is not iterable: bool", none⟩,
  ⟨"first_invalid", "out = zip(\"ab\", 1)\n", "shared", none, none, "zip: argument #1 is not iterable: string", none⟩,
  ⟨"fault_beats_limit", "out = zip(range(2147483647), range(2147483647), \"ab\")\n", "shared", none, none,
    "zip: argument #3 is not iterable: string", none⟩,
  ⟨"keyword_priority", r#"events = []
def mark(x): events.append(x); return x
out = zip(mark(1), strict=mark(2))
"#, "shared", none, some "[1, 2]", "zip does not accept keyword arguments", none⟩,
  ⟨"active", r#"a = [7]
def work():
    for x in a:
        rows = zip(a, a)
        return rows
out = work()
a.append(9)
events = a
"#, "shared", some "[(7, 7)]", some "[7, 9]", "", none⟩,
  ⟨"active_fault", r#"a = [7]
events = []
def work():
    for x in a:
        events.append(zip(a, a))
        a.append(9)
out = work()
"#, "shared", none, some "[[(7, 7)]]", "append: cannot append to list during iteration", none⟩,
  ⟨"spread", r#"saved = zip
def apply(zip): return zip(4)
out = (apply(lambda x: x + 1), saved(*[[1, 2], [3]]))
"#, "shared", some "(5, [(1, 3)])", none, "", none⟩,
  ⟨"invalid", "out = zip(strict=False, [1])\n", "invalid", none, none,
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
    | "empty_invalid", some (.runtime (.zipIterable 2 (.scalar (.bool false)))) => true
    | "first_invalid", some (.runtime (.zipIterable 1 (.string "ab"))) => true
    | "fault_beats_limit", some (.runtime (.zipIterable 3 (.string "ab"))) => true
    | "keyword_priority", some (.runtime (.builtinKeyword .zip "strict")) => true
    | "active_fault", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "a")).toOption == some (.list address)
    | "over_limit", some (.runtime (.zipWorkLimit 1025)) =>
      (reached.bindingValue (globalSlot "rows")).toOption.isNone
    | _, none => fixture.goError.isEmpty && fixture.category == "shared"
    | _, _ => false
  let result := if fixture.name == "over_limit" then none else fixture.result
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == result

#guard fixtures.all check

#guard Builtin.resolve "zip" == some .zip && (Builtin.resolve "set").isNone

-- Inspect the builtin before a module/loop boundary could hide a leaked guard.
#guard (Id.run do
  let state : State := { heap := #[⟨.list [.list 1, .list 1], false⟩, ⟨.list [], false⟩], iterators := [0, 91, 0] }
  let .ok _ installed := Builtins.zipAcquire 1 [.list 0, .list 0, .list 1] state | return false
  let .ok (.list 4) reached := Builtins.invoke .zip ⟨[.list 0, .list 0], []⟩ state | return false
  let some ⟨.list [.tuple 2, .tuple 3], false⟩ := reached.heap[4]? | return false
  let .ok first := reached.heap.tupleFields 2 | return false
  let .ok second := reached.heap.tupleFields 3 | return false
  return installed.iterators == [1, 0, 0, 0, 91, 0] && reached.iterators == state.iterators &&
    reached.heap.size == 5 && first == [.list 1, .list 1] && second == first)

#guard (Id.run do
  let state : State := { heap := #[⟨.list (List.replicate 1025 (.scalar .none)), false⟩, ⟨.list [], false⟩], iterators := [0, 91, 0] }
  let .error (.zipIterable 2 (.scalar .none)) rejected := Builtins.invoke .zip ⟨[.list 1, .scalar .none, .list 8], []⟩ state | return false
  let .error (.danglingAddress 8) unread := Builtins.invoke .zip ⟨[.list 1, .list 8, .scalar .none], []⟩ state | return false
  let .error (.zipWorkLimit 1025) stopped := Builtins.invoke .zip ⟨[.list 0, .list 0], []⟩ state | return false
  return [rejected, unread, stopped].all fun next => next.iterators == state.iterators && decide (next.heap = state.heap))

end Silmaril.Languages.Starlark.Frontend.Module.ZipChecks

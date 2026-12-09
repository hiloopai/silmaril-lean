module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Key.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.CodepointSortedChecks

open Lists Functions Modules

-- Counted expressions from builtins.star:56 and 59 are wrapped in `out`.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"comparison_fault", r#"events = []
def key(c):
    events.append(c)
    return c if c == 233 else str(c)
out = sorted("aé😿".codepoint_ords(), key=key, reverse=True)
"#,
    "shared", none, some "[97, 233, 128575]", "int < string not implemented", none⟩, some (.comparisonType (.scalar (.int 233)) (.string "128575"))⟩,
  ⟨⟨"counted_fault_pin", r#"out = sorted([1, 2, None, 3])
"#,
    "shared", none, none, "int < NoneType not implemented", none⟩, some (.comparisonType (.scalar (.int 3)) (.scalar .none))⟩,
  ⟨⟨"counted_pin", r#"out = sorted([42, 123, 3], reverse=True)
"#,
    "shared", some "[123, 42, 3]", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_key", r#"events = []
def key(c):
    events.append(c)
    return 1 // 0
out = sorted(("😿" * 20 + "é"[0]).codepoints(), key=key)
"#,
    "wider", none, some "[\"😿\"]", "floored division by zero", none⟩, some (.sortedSequentialLimit 20)⟩,
  ⟨⟨"cutoff_plain", r#"out = len(sorted(("😿" * 20 + "a").codepoint_ords()))
"#,
    "wider", some "21", none, "", none⟩, some (.sortedSequentialLimit 20)⟩,
  ⟨⟨"empty", r#"def key(x): return 1 // 0
out = (sorted("".codepoints(), key=key), sorted("".codepoint_ords()))
"#,
    "shared", some "([], [])", none, "", none⟩, none⟩,
  ⟨⟨"exact_cap", r#"events = []
def key(c):
    events.append(c)
    return c
out = sorted(("😿" * 19 + "a").codepoint_ords(), key=key)
"#,
    "shared", some "[97, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575]", some "[128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 128575, 97]", "", none⟩, none⟩,
  ⟨⟨"fresh", r#"view = "é".codepoints()
a = sorted(view)
b = sorted(view)
a.append("!")
out = (a, b)
"#,
    "shared", some "([\"é\", \"!\"], [\"é\"])", none, "", none⟩, none⟩,
  ⟨⟨"invalid", r#"out = sorted(reverse=True, "é".codepoints())
"#,
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"key_fault", r#"events = []
def key(c):
    events.append(c)
    return 1 // (c - 233)
out = sorted("aé😿".codepoint_ords(), key=key)
"#,
    "shared", none, some "[97, 233]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"key_outer_guard", r#"src = [0]
events = []
def key(c):
    events.append(c)
    src.append(8)
    return c
def run():
    for x in src:
        for y in src:
            return sorted("éab".codepoints(), key=key)
out = run()
"#,
    "shared", none, some "[\"é\"]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"key_success_unwind", r#"src = [0]
events = []
def key(c):
    events.append(c)
    return len(src)
def run():
    for x in src:
        for y in src:
            return sorted("éa".codepoints(), key=key, reverse=True)
a = run()
src.append(1)
out = (a, src)
"#,
    "shared", some "([\"é\", \"a\"], [0, 1])", some "[\"é\", \"a\"]", "", none⟩, none⟩,
  ⟨⟨"key_ties", r#"events = []
def key(c):
    events.append(c)
    return 1 if c in "bB" else 0
out = sorted(iterable="bAaB".codepoints(), key=key, reverse=True)
"#,
    "shared", some "[\"b\", \"B\", \"A\", \"a\"]", some "[\"b\", \"A\", \"a\", \"B\"]", "", none⟩, none⟩,
  ⟨⟨"malformed", r#"wire = "�😿"[:6] + "é"
out = (sorted(wire.codepoints(), reverse=True), sorted(wire.codepoint_ords()))
"#,
    "shared", some "([\"�\", \"�\", \"�\", \"�\", \"é\"], [233, 65533, 65533, 65533, 65533])", none, "", none⟩, none⟩,
  ⟨⟨"paired", r#"out = (sorted("😿aé".codepoints()), sorted("😿aé".codepoint_ords(), reverse=True))
"#,
    "shared", some "([\"a\", \"é\", \"😿\"], [128575, 233, 97])", none, "", none⟩, none⟩,
  ⟨⟨"public_len", r#"out = len("é".codepoints())
"#,
    "shared", none, none, "len: value of type string.codepoints has no len", none⟩, some (.builtinType .len (.stringCodepoints false #[195,169]))⟩,
  ⟨⟨"raw_fault", r#"out = sorted("é"[0])
"#,
    "shared", none, none, "sorted: for parameter iterable: got string, want iterable", none⟩, some (.builtinType .sorted (Lists.Value.ofStringBytes #[195]))⟩,
  ⟨⟨"sorted_cutoff", r#"out = sorted([0] * 19 + [None, -1])
"#,
    "wider", none, none, "NoneType < int not implemented", none⟩, some (.sortedWorkLimit 21)⟩,
  ⟨⟨"sorted_key", r#"events = []
def k(x):
    events.append(x)
    return -x
out = sorted(("é"[:1] + "aé").codepoint_ords(), key=k, reverse=True)
"#,
    "shared", some "[97, 233, 65533]", some "[65533, 97, 233]", "", none⟩, none⟩,
  ⟨⟨"sorted_runes", r#"out = sorted(("é"[:1] + "𝄞aa").codepoints())
"#,
    "shared", some "[\"a\", \"a\", \"�\", \"𝄞\"]", none, "", none⟩, none⟩,
  ⟨⟨"validation", r#"events = []
def mark(i, value):
    events.append(i)
    return value
out = sorted(mark(1, "é".codepoints()), mark(2, None), reverse=mark(3, 9))
"#,
    "shared", none, some "[1, 2, 3]", "sorted: for parameter key: got NoneType, want callable", none⟩, some (.sortedKeyType (.scalar .none))⟩,
  ⟨⟨"wire_rows", r#"rows = [("tag", "😿é"), ("id", "A"), ("broken", "é"[0] + "Z")]
out = [(label, sorted(wire.codepoint_ords())) for label, wire in rows]
"#,
    "shared", some "[(\"tag\", [233, 128575]), (\"id\", [65]), (\"broken\", [90, 65533])]", none, "", none⟩, none⟩]

def fixtures : List InlineDefinitionChecks.Fixture := controls.map Prod.fst

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (entry : InlineDefinitionChecks.Fixture × Option Lists.Error) : Bool := Id.run do
  let (fixture, expected) := entry
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 44)
  let caller : State := ({ iterators := [91, 91] } : State).write scratch sentinel
  let (state, error) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let expectedValue := if fixture.category == "wider" then none else fixture.result
  let matched := match fixture.name, error with
    | "key_outer_guard", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "src")).toOption == some (.list address) &&
        render reached "src" == some "[0]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  let expectedEvents := if fixture.name == "cutoff_key" then some "[]" else fixture.events
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == expectedEvents && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

open Lists.Iteration in
private def cutoffFrontier : Bool := Id.run do
  let bytes := (List.replicate 20 ([240, 159, 152, 191] : List UInt8)).flatten.toArray.push 195
  let source : Lists.Value := .stringCodepoints true bytes
  let state : State := { iterators := [0, 0, 91], heap := #[⟨.list [], false⟩] }
  let some cursor := Builtins.sortRuneSource source | return false
  let (items, tail@(.runes _ runeTail)) := cursor.boundedPrefix Builtins.sortedLimit | return false
  let .error (.sortedSequentialLimit 20) stopped := Builtins.sortedKeyAt (fun _ => allocate []) source false state
    | return false
  return items == List.replicate 20 (.scalar (.int 128575)) && runeTail.offset == 80 && !tail.exhausted &&
    stopped.iterators == state.iterators && stopped.heap == state.heap

#guard cutoffFrontier

end Silmaril.Languages.Starlark.Frontend.Module.CodepointSortedChecks

module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.CodepointReversedChecks

open Lists Functions Modules

-- Counted call and negative carrier from builtins.star:77 and string.star:429.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"alias_counted", r#"x = []
rows = reversed([x, "é", x])
x.append(3)
out = rows
"#,
    "shared", some "[[3], \"é\", [3]]", none, "", none⟩, none⟩,
  ⟨⟨"arity_priority", r#"out = reversed("é".codepoints(), 0)
"#,
    "shared", none, none, "reversed: got 2 arguments, want 1", none⟩, some (.builtinArity .reversed 1 1 2)⟩,
  ⟨⟨"codepoint_no_len", r#"out = len("é".codepoints())
"#,
    "shared", none, none, "len: value of type string.codepoints has no len", none⟩, some (.builtinType .len (.stringCodepoints false #[195,169]))⟩,
  ⟨⟨"empty", r#"out = (reversed("".codepoints()), reversed("".codepoint_ords()))
"#,
    "shared", some "([], [])", none, "", none⟩, none⟩,
  ⟨⟨"exact_cap", r#"rows = reversed(("a" + "😿" * 1023).codepoint_ords())
out = (len(rows), rows[0], rows[-1])
"#,
    "shared", some "(1024, 128575, 97)", none, "", none⟩, none⟩,
  ⟨⟨"fresh", r#"view = ("é" + "😿"[:1]).codepoints()
left = reversed(view)
right = reversed(view)
left.append("!")
out = (left, right)
"#,
    "shared", some "([\"�\", \"é\", \"!\"], [\"�\", \"é\"])", none, "", none⟩, none⟩,
  ⟨⟨"invalid", r#"out = reversed(src=None, "é".codepoints())
"#,
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"keyword_priority", r#"events = []
def mark(n, x):
    events.append(n)
    return x
out = reversed(mark(1, "é".codepoints()), mark(2, 0), src=mark(3, None))
"#,
    "shared", none, some "[1, 2, 3]", "reversed: unexpected keyword arguments", none⟩, some (.builtinKeyword .reversed "src")⟩,
  ⟨⟨"malformed_widths", r#"out = reversed(("�" + "😿"[:3] + "é").codepoint_ords())
"#,
    "shared", some "[233, 65533, 65533, 65533, 65533]", none, "", none⟩, none⟩,
  ⟨⟨"missing", r#"out = reversed()
"#,
    "shared", none, none, "reversed: got 0 arguments, want 1", none⟩, some (.builtinArity .reversed 1 1 0)⟩,
  ⟨⟨"operand_effects", r#"events = []
def make():
    events.append(1)
    return ("é"[0] + "ab").codepoints()
out = reversed(make())
"#,
    "shared", some "[\"b\", \"a\", \"�\"]", some "[1]", "", none⟩, none⟩,
  ⟨⟨"operand_error", r#"events = []
def stop():
    events.append(1)
    return 1 // 0
out = reversed(stop())
"#,
    "shared", none, some "[1]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"outer_cutoff", r#"events = []
src = [0]
def run():
    for marker in src:
        events.append(1)
        rows = reversed(("😿" * 1025).codepoint_ords())
        events.append(len(rows))
    return events
out = run()
"#,
    "wider", some "[1, 1025]", some "[1, 1025]", "", none⟩, some (.reversedSequentialLimit 1024)⟩,
  ⟨⟨"outer_guard", r#"events = []
src = [0]
def run():
    for marker in src:
        for marker2 in src:
            rows = reversed(("é"[0] + "Z").codepoint_ords())
            events.append(rows)
            src.append(1)
    return 0
out = run()
"#,
    "shared", none, some "[[90, 65533]]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"outer_guard_success", r#"src = [0]
def run():
    for marker in src:
        for marker2 in src:
            return reversed("aé😿".codepoints())
    return None
rows = run()
src.append(1)
out = (rows, src)
"#,
    "shared", some "([\"😿\", \"é\", \"a\"], [0, 1])", none, "", none⟩, none⟩,
  ⟨⟨"overflow_cap", r#"events = []
def source():
    events.append(1)
    return ("a" + "😿" * 1024).codepoint_ords()
rows = reversed(source())
out = (len(rows), rows[0], rows[-1])
"#,
    "wider", some "(1025, 128575, 97)", some "[1]", "", none⟩, some (.reversedSequentialLimit 1024)⟩,
  ⟨⟨"overflow_malformed", r#"rows = reversed(("😿" * 1024)[1:].codepoints())
out = (len(rows), rows[0], rows[-3:])
"#,
    "wider", some "(1026, \"😿\", [\"�\", \"�\", \"�\"])", none, "", none⟩, some (.reversedSequentialLimit 1024)⟩,
  ⟨⟨"paired_views", r#"out = (reversed(("é"[:1] + "😿x").codepoints()), reversed("é😿a".codepoint_ords()))
"#,
    "shared", some "([\"x\", \"😿\", \"�\"], [97, 128575, 233])", none, "", none⟩, none⟩,
  ⟨⟨"pin_list", r#"out = reversed([1, 144, 81, 16])
"#,
    "shared", some "[16, 81, 144, 1]", none, "", none⟩, none⟩,
  ⟨⟨"pin_string", r#"out = reversed("abc")
"#,
    "shared", none, none, "reversed: for parameter 1: got string, want iterable", none⟩, some (.builtinType .reversed (.string "abc"))⟩,
  ⟨⟨"sorted_unhandled", r#"out = sorted("éa".codepoints())
"#,
    "shared", some "[\"a\", \"é\"]", none, "", none⟩, none⟩,
  ⟨⟨"wire_rows", r#"samples = [("id", "A"), ("tag", "é😿"), ("broken", "é"[0] + "Z")]
out = [(name, reversed(wire.codepoint_ords())) for name, wire in samples]
"#,
    "shared", some "[(\"id\", [65]), (\"tag\", [128575, 233]), (\"broken\", [90, 65533])]", none, "", none⟩, none⟩]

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
    | "outer_guard", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "src")).toOption == some (.list address) &&
        render reached "src" == some "[0]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  let expectedEvents := if fixture.name == "outer_cutoff" then some "[1]" else fixture.events
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == expectedEvents && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

open Lists.Iteration in
private def cutoffFrontier : Bool := Id.run do
  let bytes := (List.replicate 1024 ([240, 159, 152, 191] : List UInt8)).flatten.toArray.push 195
  let source : Lists.Value := .stringCodepoints true bytes
  let state : State := { iterators := [0, 0, 91], heap := #[⟨.list [], false⟩] }
  let .ok (none, cursor) setup := Builtins.acquireReversedSequential source state | return false
  let (values, tail@(.runes _ runeTail)) := cursor.boundedPrefix Builtins.reversedLimit | return false
  let .error (.reversedSequentialLimit 1024) stopped := Builtins.reversedAt source state | return false
  return setup.iterators == [0, 0, 91] && setup.heap == state.heap &&
    values == List.replicate 1024 (.scalar (.int 128575)) &&
    runeTail.offset == 4096 && !tail.exhausted && stopped.iterators == state.iterators && stopped.heap == state.heap

#guard cutoffFrontier

end Silmaril.Languages.Starlark.Frontend.Module.CodepointReversedChecks

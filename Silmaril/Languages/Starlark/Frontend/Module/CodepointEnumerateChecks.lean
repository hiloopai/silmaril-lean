module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.CodepointEnumerateChecks

open Lists Functions Modules

-- Counted calls extracted from builtins.star:158–159; rune calls are custom witnesses.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"carrier_first", r#"out = enumerate("é", None)
"#,
    "shared", none, none, "enumerate: for parameter 1: got string, want iterable", none⟩, some (.builtinType .enumerate (.string "é"))⟩,
  ⟨⟨"empty", r#"out = (enumerate("".codepoints()), enumerate("".codepoint_ords(), -9223372036854775808))
"#,
    "shared", some "([], [])", none, "", none⟩, none⟩,
  ⟨⟨"exact_cap", r#"rows = enumerate(("😿" * 1024).codepoint_ords(), -7)
out = (len(rows), rows[0], rows[-1])
"#,
    "shared", some "(1024, (-7, 128575), (1016, 128575))", none, "", none⟩, none⟩,
  ⟨⟨"fresh", r#"view = ("é" + "😿"[:1]).codepoints()
left = enumerate(view)
right = enumerate(view)
left.append((9, "!"))
out = (left, right)
"#,
    "shared", some "([(0, \"é\"), (1, \"�\"), (9, \"!\")], [(0, \"é\"), (1, \"�\")])", none, "", none⟩, none⟩,
  ⟨⟨"invalid", r#"out = enumerate(start=1, "é".codepoint_ords())
"#,
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"keyword_first", r#"events = []
def mark(n, x):
    events.append(n)
    return x
out = enumerate(mark(1, "é".codepoints()), mark(2, None), start=mark(3, 3))
"#,
    "shared", none, some "[1, 2, 3]", "enumerate: unexpected keyword arguments", none⟩, some (.builtinKeyword .enumerate "start")⟩,
  ⟨⟨"nested_guard", r#"events = []
xs = [0]
def run():
    for marker in xs:
        rows = enumerate(("é"[:1] + "a").codepoint_ords())
        events.append(rows)
        xs.append(1)
    return 0
out = run()
"#,
    "shared", none, some "[[(0, 65533), (1, 97)]]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"operand_effects", r#"events = []
def source():
    events.append(1)
    return ("é"[:1] + "a").codepoints()
def start():
    events.append(2)
    return -1
out = enumerate(source(), start())
"#,
    "shared", some "[(-1, \"�\"), (0, \"a\")]", some "[1, 2]", "", none⟩, none⟩,
  ⟨⟨"operand_fault", r#"events = []
def mark(n, x):
    events.append(n)
    return x
def stop():
    events.append(2)
    return 1 // 0
out = enumerate(mark(1, "é".codepoints()), stop())
"#,
    "shared", none, some "[1, 2]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"overflow_cap", r#"events = []
def source():
    events.append(1)
    return ("😿" * 1025).codepoint_ords()
rows = enumerate(source(), -7)
out = (len(rows), rows[-1])
"#,
    "wider", some "(1025, (1017, 128575))", some "[1]", "", none⟩, some (.enumerateSequentialLimit 1024)⟩,
  ⟨⟨"overflow_invalid_bytes", r#"rows = enumerate(("😿" * 1024)[1:].codepoints())
out = (len(rows), rows[0], rows[2], rows[-1])
"#,
    "wider", some "(1026, (0, \"�\"), (2, \"�\"), (1025, \"😿\"))", none, "", none⟩, some (.enumerateSequentialLimit 1024)⟩,
  ⟨⟨"pin_elems", r#"out = enumerate("abc".elems())
"#,
    "shared", some "[(0, \"a\"), (1, \"b\"), (2, \"c\")]", none, "", none⟩, none⟩,
  ⟨⟨"pin_offset", r#"out = enumerate([False, True, None], 42)
"#,
    "shared", some "[(42, False), (43, True), (44, None)]", none, "", none⟩, none⟩,
  ⟨⟨"rune_widths", r#"out = enumerate(("�" + "😿"[:3] + "é").codepoint_ords())
"#,
    "shared", some "[(0, 65533), (1, 65533), (2, 65533), (3, 65533), (4, 233)]", none, "", none⟩, none⟩,
  ⟨⟨"start_before_cutoff", r#"out = enumerate(("😿" * 1025).codepoint_ords(), None)
"#,
    "shared", none, none, "enumerate: for parameter 2: got NoneType, want int", none⟩, some (.enumerateStartType (.scalar .none))⟩,
  ⟨⟨"start_overflow", r#"out = enumerate("".codepoint_ords(), 9223372036854775808)
"#,
    "shared", none, none, "enumerate: for parameter 2: 9223372036854775808 out of range (want value in signed 64-bit range)", none⟩, some (.enumerateStartOverflow 9223372036854775808)⟩,
  ⟨⟨"start_type", r#"out = enumerate("".codepoints(), True)
"#,
    "shared", none, none, "enumerate: for parameter 2: got bool, want int", none⟩, some (.enumerateStartType (.scalar (.bool true)))⟩,
  ⟨⟨"wire_rows", r#"raw = "é" + "😿"[:3] + "Z"
first = enumerate(raw.codepoints(), -2)
second = enumerate(raw.codepoint_ords(), 4)
out = (first, second)
"#,
    "shared", some "([(-2, \"é\"), (-1, \"�\"), (0, \"�\"), (1, \"�\"), (2, \"Z\")], [(4, 233), (5, 65533), (6, 65533), (7, 65533), (8, 90)])", none, "", none⟩, none⟩,
  ⟨⟨"wrapped", r#"out = enumerate("aé😿".codepoints(), 9223372036854775807)
"#,
    "shared", some "[(9223372036854775807, \"a\"), (-9223372036854775808, \"é\"), (-9223372036854775807, \"😿\")]", none, "", none⟩, none⟩,
  ⟨⟨"zip_empty_unknown", r#"out = zip(["a", "b"], "".codepoint_ords(), [1])
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"zip_known_control", r#"out = zip("ab".elems(), [1])
"#,
    "shared", some "[(\"a\", 1)]", none, "", none⟩, none⟩,
  ⟨⟨"zip_mixed", r#"out = zip(("é"[:1] + "ab").codepoints(), [7, 8], "😿ay".codepoint_ords())
"#,
    "shared", some "[(\"�\", 7, 128575), (\"a\", 8, 97)]", none, "", none⟩, none⟩,
  ⟨⟨"zip_validate_late", r#"out = zip([], "é".codepoints(), 3)
"#,
    "shared", none, none, "zip: argument #3 is not iterable: int", none⟩, some (.zipIterable 3 (.scalar (.int 3)))⟩,
  ⟨⟨"zip_zero_left", r#"out = zip([], ("é"[:1] + "a").codepoints())
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"zip_zero_right", r#"out = zip(("é"[:1] + "a").codepoints(), [])
"#,
    "shared", some "[]", none, "", none⟩, none⟩]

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
    | "nested_guard", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "xs")).toOption == some (.list address) &&
        render reached "xs" == some "[0]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

end Silmaril.Languages.Starlark.Frontend.Module.CodepointEnumerateChecks

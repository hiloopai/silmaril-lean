module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.CodepointExtremumChecks

open Lists Functions Modules

-- The pinned scalar-expression wrappers are from builtins.star:149–150.
-- Wider rows separate other consumers from the deliberate extrema work boundary.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"compare_fault", r#"events = []
def key(x):
    events.append(x)
    if x == "a":
        return 1
    if x == "�":
        return "fault"
    return 1 // 0
out = max(("a" + "😿"[:1] + "z").codepoints(), key=key)
"#,
    "shared", none, some "[\"a\", \"�\"]", "max: string > int not implemented", none⟩, some (.comparisonType (.string "fault") (.scalar (.int 1)))⟩,
  ⟨⟨"comprehension_candidate", "out = [x for x in (\"é\"[:1] + \"a\").codepoints() if x != \"a\"]\n",
    "shared", some "[\"�\"]", none, "", none⟩, none⟩,
  ⟨⟨"empty_ordinal", "out = max(\"\".codepoint_ords())\n",
    "shared", none, none, "max: argument is an empty sequence", none⟩, some (.extremumEmpty .maximum)⟩,
  ⟨⟨"empty_text", "out = min(\"\".codepoints())\n",
    "shared", none, none, "min: argument is an empty sequence", none⟩, some (.extremumEmpty .minimum)⟩,
  ⟨⟨"enumerate_candidate", "out = enumerate((\"é\"[:1] + \"a\").codepoint_ords(), 3)\n",
    "shared", some "[(3, 65533), (4, 97)]", none, "", none⟩, none⟩,
  ⟨⟨"exact_cap", "out = (max((\"😿\" * 1024).codepoint_ords()), min((\"é\" * 1024).codepoints()))\n",
    "shared", some "(128575, \"é\")", none, "", none⟩, none⟩,
  ⟨⟨"first_tie", r#"events = []
def key(x):
    events.append(x)
    return 0
out = (min(("é" + "😿"[:1] + "a").codepoints(), key=key), max("é😿a".codepoint_ords(), key=key))
"#,
    "shared", some "(\"é\", 233)", some "[\"é\", \"�\", \"a\", 233, 128575, 97]", "", none⟩, none⟩,
  ⟨⟨"invalid", "out = min(\"é\".codepoints(\n",
    "invalid", none, none, "got end of file, want ')'", some (.unclosedDelimiter ")")⟩, none⟩,
  ⟨⟨"key_fault", r#"events = []
def key(x):
    events.append(x)
    return 1 // (x - 233)
out = min(("Aé" + "😿"[:1] + "z").codepoint_ords(), key=key)
"#,
    "shared", none, some "[65, 233]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"last_allowed_fault", r#"events = []
def key(x):
    if x == 122:
        events.append(x)
        return 1 // 0
    return x
out = max((("😿" * 1023) + "za").codepoint_ords(), key=key)
"#,
    "shared", none, some "[122]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"loop_candidate", r#"def run():
    for x in ("😿"[:1] + "a").codepoint_ords():
        return x
out = run()
"#,
    "shared", some "65533", none, "", none⟩, none⟩,
  ⟨⟨"outer_guard", r#"events = []
xs = [1]
def key(x):
    events.append(x)
    xs.append(2)
    return x
def run():
    for item in xs:
        return max(("é"[:1] + "a").codepoint_ords(), key=key)
out = run()
"#,
    "shared", none, some "[65533]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"over_cap", r#"events = []
def key(x):
    if x == 122:
        events.append(x)
        return 1 // 0
    return x
out = max((("😿" * 1024) + "z").codepoint_ords(), key=key)
"#,
    "wider", none, some "[122]", "floored division by zero", none⟩, some (.extremumWorkLimit .maximum 1024)⟩,
  ⟨⟨"over_malformed_cap", "out = max((\"😿\" * 1024)[1:].codepoint_ords())\n",
    "wider", some "128575", none, "", none⟩, some (.extremumWorkLimit .maximum 1024)⟩,
  ⟨⟨"pin_text_max", "out = max(\"one\", \"two\", \"three\", \"four\")\n",
    "shared", some "\"two\"", none, "", none⟩, none⟩,
  ⟨⟨"pin_text_min", "out = min(\"one\", \"two\", \"three\", \"four\")\n",
    "shared", some "\"four\"", none, "", none⟩, none⟩,
  ⟨⟨"protocol_keyword", r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = max(mark(1, "é".codepoints()), key=mark(2, None))
"#,
    "shared", none, some "[1, 2]", "max: for parameter \"key\": got NoneType, want callable", none⟩, some (.extremumKeyType .maximum (.scalar .none))⟩,
  ⟨⟨"raw_vs_replacement", "out = (max(\"é\"[:1].codepoint_ords()), max(\"�\".codepoint_ords()), min(\"🙂�\".codepoints()))\n",
    "shared", some "(65533, 65533, \"�\")", none, "", none⟩, none⟩,
  ⟨⟨"reentrant", r#"events = []
view = ("é" + "😿"[:1] + "a").codepoints()
def key(x):
    events.append((x, min(view)))
    return 0
out = max(view, key=key)
"#,
    "shared", some "\"é\"", some "[(\"é\", \"a\"), (\"�\", \"a\"), (\"a\", \"a\")]", "", none⟩, none⟩,
  ⟨⟨"scan_ords", "out = (min((\"😿\"[:3] + \"é\").codepoint_ords()), max((\"😿\"[:3] + \"é\").codepoint_ords()))\n",
    "shared", some "(233, 65533)", none, "", none⟩, none⟩,
  ⟨⟨"scan_text", "out = (min(\"Йé😿a\".codepoints()), max(\"Йé😿a\".codepoints()))\n",
    "shared", some "(\"a\", \"😿\")", none, "", none⟩, none⟩,
  ⟨⟨"zip_candidate", "out = zip((\"é\"[:1] + \"a\").codepoints(), [7])\n",
    "shared", some "[(\"�\", 7)]", none, "", none⟩, none⟩]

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
      (reached.bindingValue (globalSlot "xs")).toOption == some (.list address) &&
        render reached "xs" == some "[1]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == (if fixture.name == "over_cap" then some "[]" else fixture.events) && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

end Silmaril.Languages.Starlark.Frontend.Module.CodepointExtremumChecks

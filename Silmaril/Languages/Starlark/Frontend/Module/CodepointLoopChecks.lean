module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.CodepointLoopChecks

open Lists Functions Modules

-- Pinned control.star:35–43 defines loops; only the result assignment is added.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"body_fault", r#"events = []
def run():
    for x in ("a" + "😿"[:1] + "z").codepoints():
        events.append(x)
        if x == "�":
            return 1 // 0
    return 3
out = run()
"#,
    "shared", none, some "[\"a\", \"�\"]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"comp_fault", r#"events = []
def item(x):
    events.append(x)
    return 1 // (x - 65533)
out = [item(x) for x in ("a" + "é"[:1] + "z").codepoint_ords()]
"#,
    "shared", none, some "[97, 65533]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"comp_filter", r#"events = []
def keep(x):
    events.append(x)
    return x != "�"
out = [x for x in ("é" + "😿"[:1] + "a").codepoints() if keep(x)]
"#,
    "shared", some "[\"é\", \"a\"]", some "[\"é\", \"�\", \"a\"]", "", none⟩, none⟩,
  ⟨⟨"comp_nested", "out = [(x, y) for x in \"éa\".codepoints() for y in (\"😿\"[:1] + \"b\").codepoint_ords() if y != 98]\n",
    "shared", some "[(\"é\", 65533), (\"a\", 65533)]", none, "", none⟩, none⟩,
  ⟨⟨"comp_scope", r#"def run():
    x = "outer"
    xs = [x for x in "Йé😿".codepoints()]
    ys = {x: x + 1 for x in ("é" + "😿"[:1]).codepoint_ords()}
    return (x, xs, ys)
out = run()
"#,
    "shared", some "(\"outer\", [\"Й\", \"é\", \"😿\"], {233: 234, 65533: 65534})", none, "", none⟩, none⟩,
  ⟨⟨"controls", r#"events = []
def run():
    out = []
    for x in ("Aé" + "😿"[:1] + "z").codepoint_ords():
        events.append(x)
        if x == 233:
            continue
        if x == 65533:
            break
        out.append(x)
    return out
out = run()
"#,
    "shared", some "[65]", some "[65, 233, 65533]", "", none⟩, none⟩,
  ⟨⟨"early_return", r#"events = []
def run():
    for x in ("é"[:1] + "a").codepoints():
        events.append(x)
        return x
    return "empty"
out = run()
"#,
    "shared", some "\"�\"", some "[\"�\"]", "", none⟩, none⟩,
  ⟨⟨"empty", r#"events = []
def run():
    x = 9
    for x in "".codepoint_ords():
        events.append(x)
        return 1 // 0
    return x
out = run()
"#,
    "shared", some "9", some "[]", "", none⟩, none⟩,
  ⟨⟨"enumerate_candidate", "out = enumerate((\"é\"[:1] + \"a\").codepoint_ords(), 3)\n",
    "shared", some "[(3, 65533), (4, 97)]", none, "", none⟩, none⟩,
  ⟨⟨"outer_list_fault", r#"events = []
xs = [1]
def run():
    for n in xs:
        for x in ("é"[:1] + "a").codepoint_ords():
            events.append(x)
            xs.append(2)
    return 3
out = run()
"#,
    "shared", none, some "[65533]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"invalid", r#"def run():
    for x in "é".codepoints(
"#,
    "invalid", none, none, "got outdent, want primary expression", some (.unclosedDelimiter ")")⟩, none⟩,
  ⟨⟨"many", r#"def run():
    n = 0
    for x in ("😿" * 1025).codepoint_ords():
        n += 1
    return n
out = run()
"#,
    "shared", some "1025", none, "", none⟩, none⟩,
  ⟨⟨"nested_return", r#"events = []
xs = [1]
def run():
    for n in xs:
        for x in "Йé😿".codepoints():
            events.append(x)
            return (n, x)
    return None
first = run()
xs.append(2)
out = (first, xs)
"#,
    "shared", some "((1, \"Й\"), [1, 2])", some "[\"Й\"]", "", none⟩, none⟩,
  ⟨⟨"operand_fault", r#"events = []
def source():
    events.append(1)
    return 1 // 0
def run():
    for x in source():
        events.append(2)
    return 3
out = run()
"#,
    "shared", none, some "[1]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"pin_controls", r#"def loops():
  y = ""
  for x in [1, 2, 3, 4, 5]:
    if x == 2:
      continue
    if x == 4:
      break
    y = y + str(x)
  return y
out = loops()
"#,
    "shared", some "\"13\"", none, "", none⟩, none⟩,
  ⟨⟨"revisit", r#"events = []
def run():
    src = ("é" + "😿"[:1] + "a").codepoints()
    for x in src:
        for y in src:
            events.append((x, y))
            break
    return len(events)
out = run()
"#,
    "shared", some "3", some "[(\"é\", \"é\"), (\"�\", \"é\"), (\"a\", \"é\")]", "", none⟩, none⟩,
  ⟨⟨"unpack_fault", r#"events = []
def source():
    events.append(1)
    return "é".codepoints()
def run():
    for a, b in source():
        events.append(2)
    return 3
out = run()
"#,
    "shared", none, some "[1]", "got string in sequence assignment", none⟩, some (.unpackTarget (.string "é"))⟩,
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
    | "outer_list_fault", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "xs")).toOption == some (.list address) &&
        render reached "xs" == some "[1]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

end Silmaril.Languages.Starlark.Frontend.Module.CodepointLoopChecks

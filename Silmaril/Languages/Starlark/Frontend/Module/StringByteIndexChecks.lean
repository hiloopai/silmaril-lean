module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.StringByteIndexChecks

open Lists Functions Modules

-- Exact subscript expressions from pinned string.star:92–96; other success cases are standalone witnesses.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"bool_index", r#"events = []
def mark(n, x):
    events.append(n)
    return x
out = mark(1, "")[mark(2, True)]
"#,
    "shared", none, some "[1, 2]", "string index: got bool, want int", none⟩, some (.indexType)⟩,
  ⟨⟨"byte_repr", r#"out = (repr("😿"[0]), repr("😿"[-1]), len("😿"[1]), "[%s]" % repr("😿"[3]))
"#,
    "shared", some "(\"\\\"\\\\xf0\\\"\", \"\\\"\\\\xbf\\\"\", 1, \"[\\\"\\\\xbf\\\"]\")", none, "", none⟩, none⟩,
  ⟨⟨"codepoint_consumers", r#"raw = "é"[0] + "Z"
out = (enumerate(raw.codepoint_ords()), zip(raw.codepoints(), range(3)))
"#,
    "shared", some "([(0, 65533), (1, 90)], [(\"�\", 0), (\"Z\", 1)])", none, "", none⟩, none⟩,
  ⟨⟨"codepoint_index", r#"out = "é".codepoints()[0]
"#,
    "shared", none, none, "unhandled index operation string.codepoints[int]", none⟩, some (.indexTarget)⟩,
  ⟨⟨"empty_bounds", r#"out = ""[-1]
"#,
    "shared", none, none, "index -1 out of range: empty string", none⟩, some (.indexRange (-1) 0)⟩,
  ⟨⟨"float_index", r#"out = "é"[1.0]
"#,
    "shared", none, none, "string index: got float, want int", none⟩, some (.indexType)⟩,
  ⟨⟨"huge_index", r#"out = "é"[1000000000000000000000000000000]
"#,
    "shared", none, none, "string index: 1000000000000000000000000000000 out of range", none⟩, some (.stringIndexOverflow 1000000000000000000000000000000)⟩,
  ⟨⟨"index_effect_fault", r#"events = []
def mark(n, x):
    events.append(n)
    return x
def stop():
    events.append(2)
    return 1 // 0
out = mark(1, "é")[stop()]
"#,
    "shared", none, some "[1, 2]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"index_target", r#"out = 1[False]
"#,
    "shared", none, none, "unhandled index operation int[bool]", none⟩, some (.indexTarget)⟩,
  ⟨⟨"invalid", r#"out = "é"[1
"#,
    "invalid", none, none, "got end of file, want ']'", some (.unclosedDelimiter "]")⟩, none⟩,
  ⟨⟨"max_signed", r#"out = "é"[2147483647]
"#,
    "shared", none, none, "string index 2147483647 out of range [-2:1]", none⟩, some (.indexRange 2147483647 2)⟩,
  ⟨⟨"min_signed", r#"out = "é"[-2147483648]
"#,
    "shared", none, none, "string index -2147483648 out of range [-2:1]", none⟩, some (.indexRange (-2147483648) 2)⟩,
  ⟨⟨"operand_effects", r#"events = []
def mark(n, x):
    events.append(n)
    return x
out = repr(mark(1, "é")[mark(2, -1)])
"#,
    "shared", some "\"\\\"\\\\xa9\\\"\"", some "[1, 2]", "", none⟩, none⟩,
  ⟨⟨"pin_ascii", r#"out = "Hello, 世界!"[0]
"#,
    "shared", some "\"H\"", none, "", none⟩, none⟩,
  ⟨⟨"pin_bounds", r#"out = "abc"[-4]
"#,
    "shared", none, none, "string index -4 out of range [-3:2]", none⟩, some (.indexRange (-4) 3)⟩,
  ⟨⟨"pin_last", r#"out = "Hello, 世界!"[13]
"#,
    "shared", some "\"!\"", none, "", none⟩, none⟩,
  ⟨⟨"pin_negative", r#"out = "abc"[-3]
"#,
    "shared", some "\"a\"", none, "", none⟩, none⟩,
  ⟨⟨"pin_raw", r#"out = repr("Hello, 世界!"[7])
"#,
    "shared", some "\"\\\"\\\\xe4\\\"\"", none, "", none⟩, none⟩,
  ⟨⟨"raw_repeat", r#"out = repr("é"[0] * 2)
"#,
    "wider", some "\"\\\"\\\\xc3\\\\xc3\\\"\"", none, "", none⟩, some (.scalarOperation (.binaryType .mul))⟩,
  ⟨⟨"raw_resubscript", r#"wire = "Aé😿Z"[2:6]
out = (repr(wire[-4]), repr(wire[1]), len(wire[2]), list(wire[2].elem_ords()))
"#,
    "shared", some "(\"\\\"\\\\xa9\\\"\", \"\\\"\\\\xf0\\\"\", 1, [159])", none, "", none⟩, none⟩,
  ⟨⟨"receiver_fault", r#"events = []
def mark(n, x):
    events.append(n)
    return x
def stop():
    events.append(1)
    return 1 // 0
out = stop()[mark(2, -1)]
"#,
    "shared", none, some "[1]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"wide_index", r#"out = "é"[2147483648]
"#,
    "shared", none, none, "string index: 2147483648 out of range", none⟩, some (.stringIndexOverflow 2147483648)⟩,
  ⟨⟨"wide_negative", r#"out = ("é"[:1])[-2147483649]
"#,
    "shared", none, none, "string index: -2147483649 out of range", none⟩, some (.stringIndexOverflow (-2147483649))⟩,
  ⟨⟨"wire_index", r#"wire = "Aé😿Z"
chunks = [wire[1], wire[2], wire[3], wire[-5], wire[-4], wire[-3], wire[-2]]
out = ([repr(x) for x in chunks], list((chunks[0] + chunks[1]).codepoint_ords()))
"#,
    "shared", some "([\"\\\"\\\\xc3\\\"\", \"\\\"\\\\xa9\\\"\", \"\\\"\\\\xf0\\\"\", \"\\\"\\\\xf0\\\"\", \"\\\"\\\\x9f\\\"\", \"\\\"\\\\x98\\\"\", \"\\\"\\\\xbf\\\"\"], [233])", none, "", none⟩, none⟩,
  ⟨⟨"wire_keys", r#"first = "é"[0]
second = "é"[-1]
keys = {first: 1, second: 2, first + second: 3}
out = (keys["é"[:1]], keys["é"[1:]], keys["é"], first in "é", second in "é")
"#,
    "shared", some "(1, 2, 3, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"raw_upper", r#"out = ("é"[:1]).upper()
"#,
    "wider", some "\"�\"", none, "", none⟩, some (.missingAttribute (Lists.Value.ofStringBytes #[195]) "upper")⟩]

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
  let matched := decide (error = expected.map Modules.Error.runtime)
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

end Silmaril.Languages.Starlark.Frontend.Module.StringByteIndexChecks

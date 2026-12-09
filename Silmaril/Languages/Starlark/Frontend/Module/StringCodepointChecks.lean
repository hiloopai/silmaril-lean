module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.StringCodepointChecks

open Lists Functions Modules

-- Extracted expressions from pinned string.star:50–54 and 59–63.
-- The wider controls exercise consumers that still require a counted cursor.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"arity_fault", "out = \"é\".codepoints(1)\n",
    "shared", none, none, "codepoints: got 1 arguments, want 0", none⟩, some (.builtinArity (.stringCodepoints false #[195, 169]) 0 0 1)⟩,
  ⟨⟨"bound", r#"f = "é"[1:].codepoint_ords
out = list(f())
"#,
    "shared", some "[65533]", none, "", none⟩, none⟩,
  ⟨⟨"call_effects", r#"events = []
def note(i): events.append(i); return i
out = "é".codepoint_ords(note(1), key=note(2))
"#,
    "shared", none, some "[1, 2]", "codepoint_ords: unexpected keyword arguments", none⟩, some (.builtinKeyword (.stringCodepoints true #[195, 169]) "key")⟩,
  ⟨⟨"cutoff_enum", "out = enumerate(\"é\".codepoint_ords())\n",
    "shared", some "[(0, 233)]", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_for", "out = [r for r in \"é\".codepoints()]\n",
    "shared", some "[\"é\"]", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_join", "out = \"!\".join(\"éa\".codepoints())\n",
    "wider", some "\"é!a\"", none, "", none⟩, some (.builtinType (.stringJoin #[33]) (.stringCodepoints false #[195, 169, 97]))⟩,
  ⟨⟨"cutoff_max", "out = max(\"éa\".codepoint_ords())\n",
    "shared", some "233", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_min", "out = min(\"éa\".codepoint_ords())\n",
    "shared", some "97", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_reverse", "out = reversed(\"éa\".codepoints())\n",
    "shared", some "[\"a\", \"é\"]", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_sort", "out = sorted(\"éa\".codepoints())\n",
    "shared", some "[\"a\", \"é\"]", none, "", none⟩, none⟩,
  ⟨⟨"cutoff_zip", "out = zip(\"é\".codepoints(), [1])\n",
    "shared", some "[(\"é\", 1)]", none, "", none⟩, none⟩,
  ⟨⟨"decoder_edges", "out = (list(\"😿\"[:3].codepoint_ords()), list((\"😿\"[:2]+\"X\"+\"é\"[1:]+\"�\").codepoints()), list(\"��\".codepoint_ords()))\n",
    "shared", some "([65533, 65533, 65533], [\"�\", \"�\", \"X\", \"�\", \"�\"], [65533, 65533])", none, "", none⟩, none⟩,
  ⟨⟨"equality", "out = (\"é\".codepoints() == \"é\".codepoints(), \"é\".codepoints() == \"é\".codepoint_ords(), \"é\".codepoints() == \"é\".elems(), \"é\".codepoints() != \"É\".codepoints(), \"é\"[1:].codepoints() == \"�\".codepoints())\n",
    "shared", some "(True, False, False, True, False)", none, "", none⟩, none⟩,
  ⟨⟨"format_view", "out = (\"{!r}\".format(\"é\".codepoints()), \"%s\" % \"é\".codepoint_ords())\n",
    "shared", some "(\"\\\"é\\\".codepoints()\", \"\\\"é\\\".codepoint_ords()\")", none, "", none⟩, none⟩,
  ⟨⟨"hash_fault", "out = {\"é\".codepoint_ords(): 1}\n",
    "shared", none, none, "unhashable: string.codepoints", none⟩, some (.unhashableKey (.stringCodepoints true #[195, 169]))⟩,
  ⟨⟨"index_fault", "out = \"é\".codepoint_ords()[0]\n",
    "shared", none, none, "unhandled index operation string.codepoints[int]", none⟩, some .indexTarget⟩,
  ⟨⟨"invalid", "out = \"a\".codepoints(\n",
    "invalid", none, none, "got end of file, want ')'", some (.unclosedDelimiter ")")⟩, none⟩,
  ⟨⟨"labels", r#"labels = ["id", "é🙂", "😿"[:2] + "!"]
out = [(tuple(s.codepoints()), tuple(s.codepoint_ords())) for s in labels]
"#,
    "shared", some "[((\"i\", \"d\"), (105, 100)), ((\"é\", \"🙂\"), (233, 128578)), ((\"�\", \"�\", \"!\"), (65533, 65533, 33))]", none, "", none⟩, none⟩,
  ⟨⟨"len_fault", "out = len(\"é\".codepoints())\n",
    "shared", none, none, "len: value of type string.codepoints has no len", none⟩, some (.builtinType .len (.stringCodepoints false #[195, 169]))⟩,
  ⟨⟨"membership_fault", "out = \"é\" in \"é\".codepoints()\n",
    "shared", none, none, "unknown binary op: string in string.codepoints", none⟩, some (.membershipTarget (.stringCodepoints false #[195, 169]))⟩,
  ⟨⟨"nested_render", "out = repr([\"é\".codepoint_ords(), \"é\"[0:1].codepoints()])\n",
    "shared", some "\"[\\\"é\\\".codepoint_ords(), \\\"\\\\xc3\\\".codepoints()]\"", none, "", none⟩, none⟩,
  ⟨⟨"ord_empty", "out = list(\"\".codepoint_ords())\n",
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"ord_list", "out = list(\"abcЙ😿\".codepoint_ords())\n",
    "shared", some "[97, 98, 99, 1049, 128575]", none, "", none⟩, none⟩,
  ⟨⟨"ord_raw", "out = list((\"A\" + \"😿Z\"[1:]).codepoint_ords())\n",
    "shared", some "[65, 65533, 65533, 65533, 90]", none, "", none⟩, none⟩,
  ⟨⟨"ord_str", "out = str(\"abcЙ😿\".codepoint_ords())\n",
    "shared", some "\"\\\"abcЙ😿\\\".codepoint_ords()\"", none, "", none⟩, none⟩,
  ⟨⟨"ord_type", "out = type(\"abcЙ😿\".codepoint_ords())\n",
    "shared", some "\"string.codepoints\"", none, "", none⟩, none⟩,
  ⟨⟨"order_fault", "out = \"a\".codepoints() < \"b\".codepoints()\n",
    "shared", none, none, "string.codepoints < string.codepoints not implemented", none⟩, some (.comparisonType (.stringCodepoints false #[97]) (.stringCodepoints false #[98]))⟩,
  ⟨⟨"point_empty", "out = list(\"\".codepoints())\n",
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"point_list", "out = list(\"abcЙ😿\".codepoints())\n",
    "shared", some "[\"a\", \"b\", \"c\", \"Й\", \"😿\"]", none, "", none⟩, none⟩,
  ⟨⟨"point_raw", "out = list((\"A\" + \"😿Z\"[1:]).codepoints())\n",
    "shared", some "[\"A\", \"�\", \"�\", \"�\", \"Z\"]", none, "", none⟩, none⟩,
  ⟨⟨"point_str", "out = str(\"abcЙ😿\".codepoints())\n",
    "shared", some "\"\\\"abcЙ😿\\\".codepoints()\"", none, "", none⟩, none⟩,
  ⟨⟨"point_type", "out = type(\"abcЙ😿\".codepoints())\n",
    "shared", some "\"string.codepoints\"", none, "", none⟩, none⟩,
  ⟨⟨"slice_fault", "out = \"é\".codepoints()[:1]\n",
    "shared", none, none, "invalid slice operand string.codepoints", none⟩, some .sliceTarget⟩,
  ⟨⟨"truth", "out = (bool(\"\".codepoints()), any(\"\\x00\".codepoint_ords()), all(\"a\\x00z\".codepoint_ords()), all(\"\\x00\".codepoints()), any(\"\".codepoint_ords()))\n",
    "shared", some "(True, False, False, True, False)", none, "", none⟩, none⟩,
  ⟨⟨"truth_scan", "out = (bool(\"\".codepoints()), any((\"%c\" % 0).codepoint_ords()), all((\"a%c\" % 0 + \"😿\"[:2]).codepoint_ords()), all((\"%c\" % 0).codepoints()), any(\"\".codepoint_ords()))\n",
    "shared", some "(True, False, False, True, False)", none, "", none⟩, none⟩,
  ⟨⟨"tuple", "out = tuple(\"é!😿\".codepoint_ords())\n",
    "shared", some "(233, 33, 128575)", none, "", none⟩, none⟩]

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
  return decide (error = expected.map Modules.Error.runtime) && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxRecDepth 8192 in
#guard controls.all check

end Silmaril.Languages.Starlark.Frontend.Module.StringCodepointChecks

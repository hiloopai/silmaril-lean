module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.StringByteSliceChecks

open Lists Functions Modules

-- Pinned result from string.star:84 (expression extracted into out).
-- The original ordinal witness is replayed independently with the predecessor.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"byte_fields", r#"v = "é"[:1]
out = (repr(v), repr("%s" % v), repr("{}".format(v)), repr(v.join("é"[1:].elems())), type(v))
"#,
    "shared", some "(\"\\\"\\\\xc3\\\"\", \"\\\"\\\\xc3\\\"\", \"\\\"\\\\xc3\\\"\", \"\\\"\\\\xa9\\\"\", \"string\")", none, "", none⟩, none⟩,
  ⟨⟨"byte_keys", r#"x = "é"[1:]
y = "é".elems()[-1]
a = {x: 4}
a[y] = 9
out = (x == y, a[x], a[("é"[1:])], len(a), x < "é", repr(a))
"#,
    "shared", some "(True, 9, 9, 1, True, \"{\\\"\\\\xa9\\\": 9}\")", none, "", none⟩, none⟩,
  ⟨⟨"byte_membership", "out = (\"é\"[1:] in \"é\", \"é\"[0:1] in \"é\"[1:], \"\" in \"é\"[1:], \"é\" in \"é\"[1:])\n",
    "shared", some "(True, False, True, False)", none, "", none⟩, none⟩,
  ⟨⟨"clip_stride", "out = list(\"é!😿\"[-99:99:2].elem_ords())\n",
    "shared", some "[195, 33, 159, 191]", none, "", none⟩, none⟩,
  ⟨⟨"invalid", "out = \"é\"[1:\n",
    "invalid", none, none, "got end of file, want primary expression", some (.unclosedDelimiter "]")⟩, none⟩,
  ⟨⟨"negative_empty", "out = (\"é\"[:-1:-1], list(\"é\"[::-1].elem_ords()))\n",
    "shared", some "(\"\", [169, 195])", none, "", none⟩, none⟩,
  ⟨⟨"pinned_elems", "out = repr(list((\"A\" + \"😿Z\"[1:]).elems()))\n",
    "shared", some "\"[\\\"A\\\", \\\"\\\\x9f\\\", \\\"\\\\x98\\\", \\\"\\\\xbf\\\", \\\"Z\\\"]\"", none, "", none⟩, none⟩,
  ⟨⟨"priority", r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, "é")[mark(2, []):mark(3, "bad"):mark(4, 0)]
"#,
    "shared", none, some "[1, 2, 3, 4]", "zero is not a valid slice step", none⟩, some .zeroSliceStride⟩,
  ⟨⟨"raw_method_wider", "out = \"é\"[1:].upper()\n",
    "wider", some "\"�\"", none, "", none⟩, some (.missingAttribute (Value.ofStringBytes #[169]) "upper")⟩,
  ⟨⟨"raw_repeat_wider", "out = repr(\"é\"[1:] * 2)\n",
    "wider", some "\"\\\"\\\\xa9\\\\xa9\\\"\"", none, "", none⟩, some (.scalarOperation (.binaryType .mul))⟩,
  ⟨⟨"raw_reslice", r#"v = "😿"[1:]
out = (list(v[::-1].elem_ords()), list(v[1].elem_ords()), len(v))
"#,
    "shared", some "([191, 152, 159], [152], 3)", none, "", none⟩, none⟩,
  ⟨⟨"reached", r#"events = []
def mark(tag, v): events.append(tag); return v
out = (mark(1, "é")[mark(2, 1):mark(3, None):mark(4, 1)], mark(5, None))[0]
"#,
    "shared", some "\"\\xa9\"", some "[1, 2, 3, 4, 5]", "", none⟩, none⟩,
  ⟨⟨"recombine", r#"s = "é😿"
rebuilt = s[:1] + s[1:3] + s[3:]
out = (rebuilt, rebuilt == s, {rebuilt: 17}[s])
"#,
    "shared", some "(\"é😿\", True, 17)", none, "", none⟩, none⟩,
  ⟨⟨"reverse_stride", "out = list(\"é!😿\"[::-2].elem_ords())\n",
    "shared", some "[191, 159, 33, 195]", none, "", none⟩, none⟩,
  ⟨⟨"reversed_wider", "out = len(reversed((\"x\" * 1024 + \"é\")[0:1025].elem_ords()))\n",
    "wider", some "1025", none, "", none⟩, some (.reversedWorkLimit 1025)⟩,
  ⟨⟨"start_fault", "out = \"é\"[True:[]:1]\n",
    "shared", none, none, "invalid start index: got bool, want int", none⟩, some (.sliceStartType (.scalar (.bool true)))⟩,
  ⟨⟨"stop_fault", "out = \"é\"[:[]:-1]\n",
    "shared", none, none, "invalid end index: got list, want int", none⟩, some (.sliceStopType (.list 1))⟩,
  ⟨⟨"stride_extreme", "out = list(\"é\"[::-2147483648].elem_ords())\n",
    "shared", some "[169]", none, "", none⟩, none⟩,
  ⟨⟨"wide_start", "out = \"é\"[-2147483649:]\n",
    "shared", none, none, "invalid start index: -2147483649 out of range", none⟩, some (.stringSliceStartOverflow (-2147483649))⟩,
  ⟨⟨"wide_stop", "out = \"é\"[:2147483648]\n",
    "shared", none, none, "invalid end index: 2147483648 out of range", none⟩, some (.stringSliceStopOverflow 2147483648)⟩,
  ⟨⟨"wide_stride", "out = \"é\"[::2147483648]\n",
    "shared", none, none, "invalid slice step: 2147483648 out of range", none⟩, some (.stringSliceStrideOverflow 2147483648)⟩,
  ⟨⟨"wire_reassemble", r#"items = ["id", "é", "😿"]
out = [(s[:1] + s[1:], list(s[1:].elem_ords())) for s in items]
"#,
    "shared", some "[(\"id\", [100]), (\"é\", [169]), (\"😿\", [159, 152, 191])]", none, "", none⟩, none⟩]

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

end Silmaril.Languages.Starlark.Frontend.Module.StringByteSliceChecks

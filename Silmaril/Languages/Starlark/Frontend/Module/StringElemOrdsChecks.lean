module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.StringElemOrdsChecks

open Lists Functions Modules

-- Extracted expressions from pinned string.star:68–74 in out assignments.
-- pin_raw exercises the byte-preserving string slice boundary.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"arity", "out = \"hi\".elem_ords(1)\n",
    "shared", none, none, "elem_ords: got 1 arguments, want 0", none⟩, some (.builtinArity (.stringElemOrds #[104, 105]) 0 0 1)⟩,
  ⟨⟨"bad_index", "out = \"é\".elem_ords()[-3]\n",
    "shared", none, none, "string.elems index -3 out of range [-2:1]", none⟩, some (.indexRange (-3) 2)⟩,
  ⟨⟨"bind", r#"method = "é".elem_ords
out = tuple(method())
"#,
    "shared", some "(195, 169)", none, "", none⟩, none⟩,
  ⟨⟨"call_priority", r#"events = []
def note(i): events.append(i); return i
out = "hi".elem_ords(note(1), other=note(2))
"#,
    "shared", none, some "[1, 2]", "elem_ords: unexpected keyword arguments", none⟩, some (.builtinKeyword (.stringElemOrds #[104, 105]) "other")⟩,
  ⟨⟨"consumers_local", r#"def save(*args):
    return args
def build(text):
    values = [0]
    values += text.elem_ords()
    values.extend("ID".elem_ords())
    return values
out = (save(*"ok".elem_ords()), reversed("é".elem_ords()), build("é"), list(enumerate("é".elem_ords())))
"#,
    "shared", some "((111, 107), [169, 195], [0, 195, 169, 73, 68], [(0, 195), (1, 169)])", none, "", none⟩, none⟩,
  ⟨⟨"copy_equality", "out = (\"é\".elem_ords() == \"é\".elem_ords(), \"é\".elem_ords() == \"é\".elems(), \"é\".elem_ords() == \"É\".elem_ords())\n",
    "shared", some "(True, False, False)", none, "", none⟩, none⟩,
  ⟨⟨"empty_truth", "out = bool(\"\".elem_ords())\n",
    "shared", some "True", none, "", none⟩, none⟩,
  ⟨⟨"format_views", r#"v = "é".elem_ords()
out = ("%s" % v, "{!r}".format(v))
"#,
    "shared", some "(\"\\\"é\\\".elem_ords()\", \"\\\"é\\\".elem_ords()\")", none, "", none⟩, none⟩,
  ⟨⟨"guarded_effects", r#"events = []
def scan(text):
    for byte in text.elem_ords():
        events.append(byte)
        if byte == 195:
            return 1 // 0
out = scan("é!")
"#,
    "shared", none, some "[195]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"hash_failure", r#"v = "é".elem_ords()
out = {v: 1}
"#,
    "shared", none, none, "unhashable: string.elems", none⟩, some (.unhashableKey (.stringElemOrds #[195, 169]))⟩,
  ⟨⟨"invalid", "out = \"a\".elem_ords(\n",
    "invalid", none, none, "got end of file, want ')'", some (.unclosedDelimiter ")")⟩, none⟩,
  ⟨⟨"keyword", "out = \"hi\".elem_ords(other=1)\n",
    "shared", none, none, "elem_ords: unexpected keyword arguments", none⟩, some (.builtinKeyword (.stringElemOrds #[104, 105]) "other")⟩,
  ⟨⟨"negative_index", "out = \"é\".elem_ords()[-1]\n",
    "shared", some "169", none, "", none⟩, none⟩,
  ⟨⟨"nested_render", "out = repr([\"é\".elem_ords(), \"é\".elems()[0].elem_ords()])\n",
    "shared", some "\"[\\\"é\\\".elem_ords(), \\\"\\\\xc3\\\".elem_ords()]\"", none, "", none⟩, none⟩,
  ⟨⟨"non_sliceable", "out = \"a\".elem_ords()[:]\n",
    "shared", none, none, "invalid slice operand string.elems", none⟩, some .sliceTarget⟩,
  ⟨⟨"not_membership", "out = 97 in \"a\".elem_ords()\n",
    "shared", none, none, "unknown binary op: int in string.elems", none⟩, some (.membershipTarget (.stringElemOrds #[97]))⟩,
  ⟨⟨"not_ordered", "out = \"a\".elem_ords() < \"b\".elem_ords()\n",
    "shared", none, none, "string.elems < string.elems not implemented", none⟩, some (.comparisonType (.stringElemOrds #[97]) (.stringElemOrds #[98]))⟩,
  ⟨⟨"pin_empty", "out = list(\"\".elem_ords())\n",
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"pin_index", "out = \"abcЙ😿\".elem_ords()[2]\n",
    "shared", some "99", none, "", none⟩, none⟩,
  ⟨⟨"pin_len", "out = len(\"abcЙ😿\".elem_ords())\n",
    "shared", some "9", none, "", none⟩, none⟩,
  ⟨⟨"pin_list", "out = list(\"abcЙ😿\".elem_ords())\n",
    "shared", some "[97, 98, 99, 208, 153, 240, 159, 152, 191]", none, "", none⟩, none⟩,
  ⟨⟨"pin_raw", "out = list((\"A\" + \"😿Z\"[1:]).elem_ords())\n",
    "shared", some "[65, 159, 152, 191, 90]", none, "", none⟩, none⟩,
  ⟨⟨"pin_str", "out = str(\"abcЙ😿\".elem_ords())\n",
    "shared", some "\"\\\"abcЙ😿\\\".elem_ords()\"", none, "", none⟩, none⟩,
  ⟨⟨"pin_type", "out = type(\"abcЙ😿\".elem_ords())\n",
    "shared", some "\"string.elems\"", none, "", none⟩, none⟩,
  ⟨⟨"raw_byte", "out = list(\"é\".elems()[1].elem_ords())\n",
    "shared", some "[169]", none, "", none⟩, none⟩,
  ⟨⟨"wider_reverse", "out = len(reversed((\"a\" * 1025).elem_ords()))\n",
    "wider", some "1025", none, "", none⟩, some (.reversedWorkLimit 1025)⟩,
  ⟨⟨"wire_scan", r#"words = ["id", "é", "😿"]
out = [(word, tuple(word.elem_ords())) for word in words]
"#,
    "shared", some "[(\"id\", (105, 100)), (\"é\", (195, 169)), (\"😿\", (240, 159, 152, 191))]", none, "", none⟩, none⟩,
  ⟨⟨"wrong_receiver", "out = [1].elem_ords()\n",
    "shared", none, none, "list has no .elem_ords field or method", none⟩, some (.missingAttribute (.list 1) "elem_ords")⟩]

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

end Silmaril.Languages.Starlark.Frontend.Module.StringElemOrdsChecks

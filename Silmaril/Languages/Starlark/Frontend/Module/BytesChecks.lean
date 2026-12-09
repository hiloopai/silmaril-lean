module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BytesChecks

open Lists Functions Modules

/-- `pin_*` preserve operand spellings, not the surrounding `assert` harness.
Length wrappers at bytes.star:38–41 preserve the complete `len` expressions. -/
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"pin_27", "out = \"abc\" != b\"abc\"\n", "shared", some "True", none, "", none⟩,
  ⟨"pin_28", r#"out = b"\012\xff\u0400\U0001F63F" == b"\n\xffЀ😿"
"#, "shared", some "True", none, "", none⟩,
  ⟨"pin_29", r#"out = rb"\r\n\t" == b"\\r\\n\\t"
"#, "shared", some "True", none, "", none⟩,
  ⟨"pin_38", "out = len(b\"A\")\n", "shared", some "1", none, "", none⟩,
  ⟨"pin_39", "out = len(b\"Ѐ\")\n", "shared", some "2", none, "", none⟩,
  ⟨"pin_40", "out = len(b\"世\")\n", "shared", some "3", none, "", none⟩,
  ⟨"pin_41", "out = len(b\"😿\")\n", "shared", some "4", none, "", none⟩,
  ⟨"type_literal", r#"out = (type(b""), type(""), type("é"[0]), len(b""), b"" != "")
"#, "shared", some "(\"bytes\", \"string\", \"string\", 0, True)", none, "", none⟩,
  ⟨"invalid_utf8_exact", r#"out = (b"\355\260\200" == b"\xED\xB0\x80", len(b"\xED\xB0\x80"), b"\303" == "é"[0], b"\377" != b"\376")
"#, "shared", some "(True, 3, False, True)", none, "", none⟩,
  ⟨"multiline", "out = (b\"\"\"é\r\n\\\rZ\x00\"\"\" == b\"é\\nZ\\0\", len(rb'''\r\\\r\n\x00'''))\n",
    "shared", some "(True, 4)", none, "", none⟩,
  ⟨"operand_order", r#"events = []
result = b"\xff"
def mark(n, v):
    events.append(n)
    return v
out = (mark(1, result) == mark(2, b"\377"), type(mark(3, result)), len(mark(4, result)))
"#, "shared", some "(True, \"bytes\", 1)", some "[1, 2, 3, 4]", "", none⟩,
  ⟨"large_octal", r#"out = rb"\400" == b"\400"
"#, "invalid", none, none, "invalid escape sequence \\400", some (.invalidQuotedEscape (.octalByteRange 256))⟩,
  ⟨"ordinary_high", r#"out = "\xff"
"#, "invalid", none, none, "non-ASCII hex escape \\xff (use \\u00FF for the UTF-8 encoding of U+00FF)", some (.invalidQuotedEscape (.nonAsciiHex 255))⟩,
  ⟨"unclosed", "out = rb'''\\z\r\n", "invalid", none, none, "unexpected EOF in string", some .unterminatedQuote⟩,
  ⟨"bad_surrogate", r#"out = b"\uD800"
"#, "invalid", none, none, "invalid Unicode code point U+D800", some (.invalidQuotedEscape (.surrogate 55296))⟩,
  ⟨"wrong_prefix_order", "out = br'abc'\n", "invalid", none, none, "got string literal, want newline", some (.expected "a semicolon or end of line")⟩,
  ⟨"wrong_prefix_case", "out = B'abc'\n", "invalid", none, none, "got string literal, want newline", some (.expected "a semicolon or end of line")⟩,
  ⟨"ordered_wider", r#"out = b"\x7f" < b"\x80"
"#, "shared", some "True", none, "", none⟩,
  ⟨"repr_wider", r#"out = repr(b"\xff")
"#, "shared", some "\"b\\\"\\\\xff\\\"\"", none, "", none⟩,
  ⟨"constructor_wider", "out = bytes([65, 66, 67])\n", "shared", some "b\"ABC\"", none, "", none⟩,
  ⟨"key_wider", "out = {b'abc': 7}\n", "shared", some "{b\"abc\": 7}", none, "", none⟩,
  ⟨"index_wider", "out = b'abc'[0]\n", "shared", some "b\"a\"", none, "", none⟩,
  ⟨"nested_compare_wider", "out = [b'abc'] == [b'abc']\n", "wider", some "True", none, "", none⟩]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91, 91] }
  match initializeModule resolved.program (fun _ => none) resolved.source caller with
  | .ok _ state =>
    let reached := { state with slots := (enter resolved.source caller).slots }
    let outOK := match fixture.name with
      | "constructor_wider" => (reached.bindingValue (globalSlot "out")).toOption == some (.bytes #[65, 66, 67])
      | "index_wider" => (reached.bindingValue (globalSlot "out")).toOption == some (.bytes #[97])
      | "key_wider" =>
        match reached.bindingValue (globalSlot "out") with
        | .ok (.dict address) => decide ((Comparison.dictionaryEntries reached.heap address).toOption = some
            [⟨.bytes #[97, 98, 99], [.binary #[97, 98, 99]], .scalar (.int 7)⟩])
        | _ => false
      | _ => render reached "out" == fixture.result
    return fixture.category == "shared" && outOK && render reached "events" == fixture.events &&
      state.iterators == caller.iterators
  | .error (.runtime error) state =>
    let reached := { state with slots := (enter resolved.source caller).slots }
    let refused := match fixture.name, error with
      | "nested_compare_wider", .comparisonType (.bytes a) (.bytes b) => a == b
      | _, _ => false
    return refused && (render reached "out").isNone && state.iterators == caller.iterators
  | .error _ _ => return false

#guard (fixtures.filter (fun fixture => !check fixture)).map (·.name) == []

#guard match lex "out = rb\"\"\"é\r\n\x00\"\"\"; q = 1\n" with
  | .ok (_ :: _ :: literal :: separator :: _) =>
    literal == ⟨.decodedBytes #[195, 169, 10, 0], ⟨⟨6, 1, 7⟩, ⟨19, 2, 5⟩⟩⟩ &&
      separator == ⟨.symbol ";", ⟨⟨19, 2, 5⟩, ⟨20, 2, 6⟩⟩⟩
  | _ => false

#guard match lex "out = b'\\400'\n" with
  | .error diag => diag == ⟨.invalidQuotedEscape (.octalByteRange 256), ⟨⟨7, 1, 8⟩, ⟨13, 1, 14⟩⟩⟩
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.BytesChecks

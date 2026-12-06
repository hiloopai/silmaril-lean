module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.QuotedEscapeChecks

open Lists Functions Modules

def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"bad_hex", r#"out = "\xff"
"#,
    "invalid", none, none, "non-ASCII hex escape \\xff (use \\u00FF for the UTF-8 encoding of U+00FF)", some (.invalidQuotedEscape (.nonAsciiHex 255))⟩,
  ⟨"bad_hex_byte_width", r#"out = "\xé"
"#,
    "invalid", none, none, "invalid escape sequence \\xé", some (.invalidQuotedEscape (.invalidDigits .hex))⟩,
  ⟨"bad_hex_digit", r#"out = "\xfg\400"
"#,
    "invalid", none, none, "invalid escape sequence \\xfg", some (.invalidQuotedEscape (.invalidDigits .hex))⟩,
  ⟨"bad_octal", r#"pad = "é"; out = "\200\w"
"#,
    "invalid", none, none, "non-ASCII octal escape \\200 (use \\u0080 for the UTF-8 encoding of U+0080)", some (.invalidQuotedEscape (.nonAsciiOctal 128))⟩,
  ⟨"bad_range", r#"out = "\U00110000"
"#,
    "invalid", none, none, "code point out of range: \\U00110000 (max \\U00110000)", some (.invalidQuotedEscape (.unicodeRange 0x110000))⟩,
  ⟨"bad_short_u", r#"out = "\u12"
"#,
    "invalid", none, none, "truncated escape sequence \\u12", some (.invalidQuotedEscape (.shortDigits .shortUnicode))⟩,
  ⟨"bad_surrogate", r#"out = "\uD800"
"#,
    "invalid", none, none, "invalid Unicode code point U+D800", some (.invalidQuotedEscape (.surrogate 0xd800))⟩,
  ⟨"bytes_only", r#"out = b"\000\xff"
"#,
    "wider", some "b\"\\x00\\xff\"", none, "", none⟩,
  ⟨"controls", r#"out = list("\a\b\f\n\r\t\v".elem_ords())
"#,
    "shared", some "[7, 8, 12, 10, 13, 9, 11]", none, "", none⟩,
  ⟨"eof_backslash", r#"out = "\w\"#,
    "invalid", none, none, "unexpected EOF in string", some (.unterminatedQuote)⟩,
  ⟨"escaped_delimiters", r#"out = ("\"\'\\\0x", '\'\"\\\x00y', r"\"\0", r'\'\x00')
"#,
    "shared", some "(\"\\\"'\\\\\\x00x\", \"'\\\"\\\\\\x00y\", \"\\\\\\\"\\\\0\", \"\\\\'\\\\x00\")", none, "", none⟩,
  ⟨"hash_corpus_full", r#"wanthash = {
    "": 0,
    "\0" * 100: 0,
    "hello": 99162322,
    "world": 113318802,
    "Hello, 世界!": 417292677,
}
gothash = {s: hash(s) for s in wanthash}
out = gothash
"#,
    "shared", some "{\"\": 0, \"\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\": 0, \"hello\": 99162322, \"world\": 113318802, \"Hello, 世界!\": 417292677}", none, "", none⟩,
  ⟨"literal_nul", "out = (len(\"A\x00Z\"), list(r\"A\x00Z\".elem_ords()), hash(\"A\x00Z\"))\n",
    "shared", some "(3, [65, 0, 90], 62555)", none, "", none⟩,
  ⟨"newline_cr", "out = (\"x\\\rY\", r\"x\\\rY\")\n",
    "shared", some "(\"xY\", \"x\\\\\\nY\")", none, "", none⟩,
  ⟨"newline_crlf", "out = (\"é\\\r\nZ\", r\"é\\\r\nZ\")\n",
    "shared", some "(\"éZ\", \"é\\\\\\nZ\")", none, "", none⟩,
  ⟨"octal_hex", r#"out = [list(s.elem_ords()) for s in ["\0", "\0007", "\08", "\378", "\17z", "\x00f", "\x7F", "\1234"]]
"#,
    "shared", some "[[0], [0, 55], [0, 56], [31, 56], [15, 122], [0, 102], [127], [83, 52]]", none, "", none⟩,
  ⟨"pin_hex_del", r#"out = '\x7f'
"#,
    "shared", some "\"\\x7f\"", none, "", none⟩,
  ⟨"pin_ordinary_rhs", r#"out = "a\\bc"
"#,
    "shared", some "\"a\\\\bc\"", none, "", none⟩,
  ⟨"pin_raw_lhs", r#"out = r"a\bc"
"#,
    "shared", some "\"a\\\\bc\"", none, "", none⟩,
  ⟨"pin_raw_repr", r#"out = r'"\xe4"'
"#,
    "shared", some "\"\\\"\\\\xe4\\\"\"", none, "", none⟩,
  ⟨"pin_split", r#"out = " a bc\n  def \t  ghi".split()
"#,
    "shared", some "[\"a\", \"bc\", \"def\", \"ghi\"]", none, "", none⟩,
  ⟨"pin_splitlines", r#"out = "\nabc\ndef".splitlines(True)
"#,
    "shared", some "[\"\\n\", \"abc\\n\", \"def\"]", none, "", none⟩,
  ⟨"pin_strip", r#"out = " \tfoo\n ".strip()
"#,
    "shared", some "\"foo\"", none, "", none⟩,
  ⟨"raw_bytes_only", r#"out = rb"\000\xff"
"#,
    "wider", some "b\"\\\\000\\\\xff\"", none, "", none⟩,
  ⟨"raw_unknown", r#"out = (r"\w\uD800\xff\400", r'\0\000\x00')
"#,
    "shared", some "(\"\\\\w\\\\uD800\\\\xff\\\\400\", \"\\\\0\\\\000\\\\x00\")", none, "", none⟩,
  ⟨"reached", r#"events = []
def mark(x):
    events.append(list(x.elem_ords()))
    return x
out = (mark("\0A"), mark(r"\0A"), hash(mark("\u00E9")))
"#,
    "shared", some "(\"\\x00A\", \"\\\\0A\", 233)", some "[[0, 65], [92, 48, 65], [195, 169]]", "", none⟩,
  ⟨"short_hex", r#"out = "\xf"
"#,
    "invalid", none, none, "truncated escape sequence \\xf", some (.invalidQuotedEscape (.shortDigits .hex))⟩,
  ⟨"unicode_boundary", r#"out = (list("\u0000\u007f\u0080\uD7FF\uE000\U0010FFFF".codepoint_ords()), hash("\U0001F600"), repr("\u00E9"[0]))
"#,
    "shared", some "([0, 127, 128, 55295, 57344, 1114111], 128512, \"\\\"\\\\xc3\\\"\")", none, "", none⟩,
  ⟨"unknown", r#"out = "\8\0"
"#,
    "invalid", none, none, "invalid escape sequence \\8", some (.invalidQuotedEscape (.unknown '8'))⟩,
  ⟨"unterminated_wins", r#"out = "\400
"#,
    "invalid", none, none, "unexpected newline in string", some (.unterminatedQuote)⟩,
  ⟨"wide_triple", r#"out = """\0
next"""
"#,
    "shared", some "\"\\x00\\nnext\"", none, "", none⟩]

private def faultSpans : List (String × Span) := [
  ("bad_hex", ⟨⟨6, 1, 7⟩, ⟨12, 1, 13⟩⟩),
  ("bad_hex_byte_width", ⟨⟨6, 1, 7⟩, ⟨12, 1, 12⟩⟩),
  ("bad_hex_digit", ⟨⟨6, 1, 7⟩, ⟨16, 1, 17⟩⟩),
  ("bad_octal", ⟨⟨18, 1, 18⟩, ⟨26, 1, 26⟩⟩),
  ("bad_range", ⟨⟨6, 1, 7⟩, ⟨18, 1, 19⟩⟩),
  ("bad_short_u", ⟨⟨6, 1, 7⟩, ⟨12, 1, 13⟩⟩),
  ("bad_surrogate", ⟨⟨6, 1, 7⟩, ⟨14, 1, 15⟩⟩),
  ("eof_backslash", ⟨⟨6, 1, 7⟩, ⟨10, 1, 11⟩⟩),
  ("short_hex", ⟨⟨6, 1, 7⟩, ⟨11, 1, 12⟩⟩),
  ("unknown", ⟨⟨6, 1, 7⟩, ⟨12, 1, 13⟩⟩),
  ("unterminated_wins", ⟨⟨6, 1, 7⟩, ⟨11, 1, 12⟩⟩)]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  -- These unchanged wider controls now reach a distinct value, but still
  -- require Go-only rendering. Keep their original source and oracle output.
  let binary : Option (Array UInt8) := match fixture.name with
    | "bytes_only" => some #[0, 255]
    | "raw_bytes_only" => some "\\000\\xff".toUTF8.data
    | _ => none
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind && (faultSpans.lookup fixture.name).all (· == diagnostic.span)
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91, 91] }
  let .ok _ state := initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let reached := { state with slots := (enter resolved.source caller).slots }
  let outOK := match binary with
    | none => render reached "out" == fixture.result
    | some payload =>
      (reached.bindingValue (globalSlot "out")).toOption == some (.bytes payload) &&
        (render reached "out").isNone
  return outOK && render reached "events" == fixture.events &&
    state.iterators == caller.iterators

#guard fixtures.all check

-- The original lexeme spans two lines and normalizes physical CRLF; result
-- byte size is independent of the source range, including the NUL coefficient.
#guard match lex "out = \"é\\\r\n\\0x\"\n" with
  | .ok (_ :: _ :: token :: _) =>
    token == ⟨.decodedString "é\x00x", ⟨⟨6, 1, 7⟩, ⟨16, 2, 5⟩⟩⟩
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.QuotedEscapeChecks

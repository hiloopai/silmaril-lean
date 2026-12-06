module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.OrdinalChecks

open Lists Functions Modules

-- Exact operands from `bytes.star:110–112` and `string.star:40–47,53`.
-- The paired check at line 53 wraps both original operands in `==`.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"arity_many", "out = ord([], b\"\", \"\")\n",
    "shared", none, none, "ord: got 3 arguments, want 1", none⟩, some (.builtinArity .ord 1 1 3)⟩,
  ⟨⟨"arity_zero", "out = ord()\n",
    "shared", none, none, "ord: got 0 arguments, want 1", none⟩, some (.builtinArity .ord 1 1 0)⟩,
  ⟨⟨"bad_type", "out = ord([])\n",
    "shared", none, none, "ord: got list, want string or bytes", none⟩, some (.builtinType .ord (.list 1))⟩,
  ⟨⟨"bad_type_none", "out = ord(None)\n",
    "shared", none, none, "ord: got NoneType, want string or bytes", none⟩, some (.builtinType .ord (.scalar .none))⟩,
  ⟨⟨"binary_distinct", "out = (ord(b\"é\"[1]), ord(\"é\"[1]), ord(bytes([169])))\n",
    "shared", some "(169, 65533, 169)", none, "", none⟩, none⟩,
  ⟨⟨"builtin_alias", r#"f = ord
out = (type(f), f("世"))
"#,
    "shared", some "(\"builtin_function_or_method\", 19990)", none, "", none⟩, none⟩,
  ⟨⟨"invalid_duplicate_keyword", "out = ord(x=b\"a\", x=\"a\")\n",
    "invalid", none, none, "keyword argument \"x\" is repeated", none⟩, none⟩,
  ⟨⟨"invalid_missing_arg", "out = ord(,)\n",
    "invalid", none, none, "got ',', want primary expression", some (.expected "an expression")⟩, none⟩,
  ⟨⟨"invalid_surrogate", "out = ord(\"\\uD800\")\n",
    "invalid", none, none, "invalid Unicode code point U+D800", some (.invalidQuotedEscape (.surrogate 55296))⟩, none⟩,
  ⟨⟨"keyword_first", r#"events = []
def mark(tag, v): events.append(tag); return v
out = ord(mark(1, []), mark(2, b""), q=mark(3, ""), z=mark(4, b"a"))
"#,
    "shared", none, some "[1, 2, 3, 4]", "ord does not accept keyword arguments", none⟩, some (.builtinKeyword .ord "q")⟩,
  ⟨⟨"keyword_zero", "out = ord(value=b\"a\")\n",
    "shared", none, none, "ord does not accept keyword arguments", none⟩, some (.builtinKeyword .ord "value")⟩,
  ⟨⟨"long_count", "out = ord(\"x\" * 1025 + \"😿\"[1:] + \"�\")\n",
    "shared", none, none, "ord: string encodes 1029 Unicode code points, want 1", none⟩, some (.ordTextLength 1029)⟩,
  ⟨⟨"nested_guard", r#"events = []
xs = [1]
def mark(tag, v): events.append(tag); return v
def f():
  for x in xs:
    for y in xs:
      return ord(mark(x + y, "😿"[1:]))
out = f()
"#,
    "shared", none, some "[2]", "ord: string encodes 3 Unicode code points, want 1", none⟩, some (.ordTextLength 3)⟩,
  ⟨⟨"operands_error", r#"events = []
def mark(tag, v): events.append(tag); return v
def stop(): events.append(2); fail("operand")
out = ord(mark(1, b""), q=stop(), z=mark(3, []))
"#,
    "shared", none, some "[1, 2]", "fail: operand", none⟩, some (.explicitFail ("fail: operand".toUTF8.data))⟩,
  ⟨⟨"pin_110", "out = ord(b\"a\")\n",
    "shared", some "97", none, "", none⟩, none⟩,
  ⟨⟨"pin_111", "out = ord(b\"ab\")\n",
    "shared", none, none, "ord: bytes has length 2, want 1", none⟩, some (.ordBytesLength 2)⟩,
  ⟨⟨"pin_112", "out = ord(b\"\")\n",
    "shared", none, none, "ord: bytes has length 0, want 1", none⟩, some (.ordBytesLength 0)⟩,
  ⟨⟨"pin_72", "out = b\"\\x7f\" < b\"\\x80\"\n",
    "wider", some "True", none, "", none⟩, some (.comparisonType (.bytes #[127]) (.bytes #[128]))⟩,
  ⟨⟨"pin_84", "out = hash(b\"abc\")\n",
    "wider", some "440920331", none, "", none⟩, some (.builtinType .hash (.bytes #[97, 98, 99]))⟩,
  ⟨⟨"replacement_binary", "out = ord(b\"\\xef\\xbf\\xbd\")\n",
    "shared", none, none, "ord: bytes has length 3, want 1", none⟩, some (.ordBytesLength 3)⟩,
  ⟨⟨"replacement_widths", "out = (ord(\"\\ufffd\"), ord(\"\\ufffd\"[0]), ord(b\"\\xef\"), ord(b\"\\xff\"), ord(b\"\\0\"), ord(\"\\0\"), ord(b\"\\x80\"))\n",
    "shared", some "(65533, 65533, 239, 255, 0, 0, 128)", none, "", none⟩, none⟩,
  ⟨⟨"repr_59", r#"hello = bytes("hello, 世界")
goodbye = bytes("goodbye")
empty = bytes("")
nonprinting = bytes("\t\n\x7F\u200D")  # TAB, NEWLINE, DEL, ZERO_WIDTH_JOINER
out = repr(hello[:-1])
"#,
    "wider", some "\"b\\\"hello, 世\\\\xe7\\\\x95\\\"\"", none, "", none⟩, some (.builtinType (.stringRender .repr) (.bytes ("hello, 世".toUTF8.data ++ #[231, 149])))⟩,
  ⟨⟨"spread_keyword", r#"events = []
def mark(tag, v): events.append(tag); return v
out = ord(*mark(1, []), **mark(2, {"x": b"a"}))
"#,
    "shared", none, some "[1, 2]", "ord does not accept keyword arguments", none⟩, some (.builtinKeyword .ord "x")⟩,
  ⟨⟨"spread_order", r#"events = []
def mark(tag, v): events.append(tag); return v
kw = {0: 0}
out = ord(*mark(1, 100), **mark(2, kw))
"#,
    "shared", none, some "[1, 2]", "keywords must be strings, not int", none⟩, some (.keywordMustBeString (.scalar (.int 0)))⟩,
  ⟨⟨"spread_success", r#"events = []
def mark(tag, v): events.append(tag); return v
out = ord(*mark(1, [b"a"]))
"#,
    "shared", some "97", some "[1]", "", none⟩, none⟩,
  ⟨⟨"string_ord_40", "out = ord(\"A\")\n",
    "shared", some "65", none, "", none⟩, none⟩,
  ⟨⟨"string_ord_41", "out = ord(\"Й\")\n",
    "shared", some "1049", none, "", none⟩, none⟩,
  ⟨⟨"string_ord_42", "out = ord(\"世\")\n",
    "shared", some "19990", none, "", none⟩, none⟩,
  ⟨⟨"string_ord_43", "out = ord(\"😿\")\n",
    "shared", some "128575", none, "", none⟩, none⟩,
  ⟨⟨"string_ord_44", "out = ord(\"Й\"[1:])\n",
    "shared", some "65533", none, "", none⟩, none⟩,
  ⟨⟨"string_ord_45", "out = ord(\"abc\")\n",
    "shared", none, none, "ord: string encodes 3 Unicode code points, want 1", none⟩, some (.ordTextLength 3)⟩,
  ⟨⟨"string_ord_46", "out = ord(\"\")\n",
    "shared", none, none, "ord: string encodes 0 Unicode code points, want 1", none⟩, some (.ordTextLength 0)⟩,
  ⟨⟨"string_ord_47", "out = ord(\"😿\"[1:])\n",
    "shared", none, none, "ord: string encodes 3 Unicode code points, want 1", none⟩, some (.ordTextLength 3)⟩,
  ⟨⟨"string_ord_53_full_pair", "out = list((\"A\" + \"😿Z\"[1:]).codepoint_ords()) == [ord(\"A\"), 0xFFFD, 0xFFFD, 0xFFFD, ord(\"Z\")]\n",
    "shared", some "True", none, "", none⟩, none⟩,
  ⟨⟨"surrogate_fragments", r#"s = "힐"[:1] + "\u0830"[-1] + "\u0080"[-1]
out = ord(s)
"#,
    "shared", none, none, "ord: string encodes 3 Unicode code points, want 1", none⟩, some (.ordTextLength 3)⟩,
  ⟨⟨"text_join_invalid", r#"left = "é"[1:]
right = "😿"[:1]
out = ord(left + right + "é")
"#,
    "shared", none, none, "ord: string encodes 3 Unicode code points, want 1", none⟩, some (.ordTextLength 3)⟩,
  ⟨⟨"text_join_valid", r#"left = "é"[:1]
right = "é"[1:]
out = (ord(left), ord(right), ord(left + right))
"#,
    "shared", some "(65533, 65533, 233)", none, "", none⟩, none⟩,
  ⟨⟨"view_wrong_type", "out = ord(\"é\".codepoints())\n",
    "shared", none, none, "ord: got string.codepoints, want string or bytes", none⟩, some (.builtinType .ord (.stringCodepoints false "é".toUTF8.data))⟩,
  ⟨⟨"wider_codepoint_spread", "out = ord(*\"é\".codepoints())\n",
    "wider", some "233", none, "", none⟩, some (.invalidStar)⟩]

def fixtures : List InlineDefinitionChecks.Fixture := controls.map Prod.fst

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (entry : InlineDefinitionChecks.Fixture × Option Lists.Error) : Bool := Id.run do
  let (fixture, expected) := entry
  if fixture.name == "invalid_duplicate_keyword" then
    let .error (.validation (.validation (.syntax (.duplicateExplicitKeyword "x")))) :=
      runUtf8 fixture.source.toUTF8 | return false
    return true
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 44)
  let caller := ({ iterators := [91, 91] } : State).write scratch sentinel
  let (state, error) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let outOK := if expected.isSome then (reached.bindingValue (globalSlot "out")).toOption.isNone
    else render reached "out" == fixture.result
  return decide (error = expected.map Modules.Error.runtime) && outOK && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel && render reached "events" == fixture.events

#guard (controls.filter (fun control => !check control)).map (·.1.name) == []

end Silmaril.Languages.Starlark.Frontend.Module.OrdinalChecks

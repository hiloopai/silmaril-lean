module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BinaryMembershipChecks

open Lists Functions Modules

-- Unchanged `bytes.star:99–101,104–107` operands in assignment wrappers.
-- The pin's `assert` and `load` harness is not part of these fixtures.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"binary_to_raw_error", "out = b\"\\xa9\" not in \"é\"[1]\n",
    "shared", none, none, "'in <string>' requires string as left operand, not bytes", none⟩, some (.stringMembershipNeedle (.bytes #[169]))⟩,
  ⟨⟨"binary_to_text_error", "out = b\"\" in \"\"\n",
    "shared", none, none, "'in <string>' requires string as left operand, not bytes", none⟩, some (.stringMembershipNeedle (.bytes #[]))⟩,
  ⟨⟨"bool_needle", "out = True in b\"\\x01\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not bool", none⟩, some (.bytesMembershipNeedle (.scalar (.bool true)))⟩,
  ⟨⟨"byte_zero_high", "out = (0 in b\"\\0\", 255 in b\"\\xff\", 128 in b\"\\x80\", 255 not in b\"\\x7f\")\n",
    "shared", some "(True, True, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"constructor_payload", r#"s = bytes("é"[1])
out = (b"�" in s, b"\xa9" not in s, 239 in s)
"#,
    "shared", some "(True, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"empty_bad_type", "out = \"\" not in b\"\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not string", none⟩, some (.bytesMembershipNeedle (.string ""))⟩,
  ⟨⟨"empty_bad_width", "out = 256 not in b\"\"\n",
    "shared", none, none, "int in bytes: 256 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange 256)⟩,
  ⟨⟨"empty_binary", "out = (b\"\" in b\"\", b\"\" in b\"abc\", b\"\" not in b\"\", b\"a\" in b\"\", 0 in b\"\")\n",
    "shared", some "(True, True, False, False, False)", none, "", none⟩, none⟩,
  ⟨⟨"float_needle", "out = 97.0 not in b\"abc\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not float", none⟩, some (.bytesMembershipNeedle (.scalar (.float 4636526185122103296)))⟩,
  ⟨⟨"invalid_missing_in", "out = b\"x\" not b\"y\"\n",
    "invalid", none, none, "got , want in", some (.expected "'in' after 'not'")⟩, none⟩,
  ⟨⟨"invalid_missing_rhs", "out = b\"x\" not in\n",
    "invalid", none, none, "got newline, want primary expression", some (.expected "an expression")⟩, none⟩,
  ⟨⟨"left_fault", r#"events = []
def mark(tag, v): events.append(tag); return v
def stop(): events.append(1); fail("left")
out = stop() in mark(2, b"")
"#,
    "shared", none, some "[1]", "fail: left", none⟩, some (.explicitFail ("fail: left".toUTF8.data))⟩,
  ⟨⟨"list_needle", "out = [] in b\"abc\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not list", none⟩, some (.bytesMembershipNeedle (.list 1))⟩,
  ⟨⟨"malformed_payload", r#"s = b"\xED\xB0\x80\0\xff\xc3\xa9"
out = (b"\xb0\x80" in s, b"\xed\x80" in s, b"\x80\0\xff" in s, b"\xa9" in s, b"�" in s, 255 in s, 0 in s, 254 not in s)
"#,
    "shared", some "(True, False, True, True, False, True, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"nested_guard", r#"events = []
xs = [1]
def mark(tag, v): events.append(tag); return v
def f():
  for x in xs:
    for y in xs:
      return mark(x, 256) not in mark(y + 1, b"")
out = f()
"#,
    "shared", none, some "[1, 2]", "int in bytes: 256 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange 256)⟩,
  ⟨⟨"no_dictionary_keys", "out = b\"a\" in {b\"a\": 1}\n",
    "wider", some "True", none, "", none⟩, some (.unhashableKey (.bytes #[97]))⟩,
  ⟨⟨"no_list_membership_widening", "out = b\"a\" in [b\"a\"]\n",
    "wider", some "True", none, "", none⟩, some (.comparisonType (.bytes #[97]) (.bytes #[97]))⟩,
  ⟨⟨"none_needle", "out = None in b\"\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not NoneType", none⟩, some (.bytesMembershipNeedle (.scalar .none))⟩,
  ⟨⟨"ordered_operands", r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, b"bc") not in mark(2, b"abcd")
"#,
    "shared", some "False", some "[1, 2]", "", none⟩, none⟩,
  ⟨⟨"ordinary_text", "out = (\"é\" in \"olé!\", \"é\"[1] in \"é\", \"\" in \"\", \"é\"[1] not in \"é\"[0], \"é\"[1:]+\"A\" in \"éA\")\n",
    "shared", some "(True, True, True, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"overlap", "out = (b\"aab\" in b\"aaab\", b\"aaab\" not in b\"aab\", b\"aca\" in b\"abacaba\", b\"aabc\" not in b\"aaab\")\n",
    "shared", some "(True, True, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"pin_100", "out = b\"bc\" in b\"dcab\"\n",
    "shared", some "False", none, "", none⟩, none⟩,
  ⟨⟨"pin_101", "out = \"bc\" in b\"dcab\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not string", none⟩, some (.bytesMembershipNeedle (.string "bc"))⟩,
  ⟨⟨"pin_104", "out = 97 in b\"abc\"\n",
    "shared", some "True", none, "", none⟩, none⟩,
  ⟨⟨"pin_105", "out = 100 in b\"abc\"\n",
    "shared", some "False", none, "", none⟩, none⟩,
  ⟨⟨"pin_106", "out = 256 in b\"abc\"\n",
    "shared", none, none, "int in bytes: 256 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange 256)⟩,
  ⟨⟨"pin_107", "out = -1 in b\"abc\"\n",
    "shared", none, none, "int in bytes: -1 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange (-1))⟩,
  ⟨⟨"pin_72", "out = b\"\\x7f\" < b\"\\x80\"\n",
    "wider", some "True", none, "", none⟩, some (.comparisonType (.bytes #[127]) (.bytes #[128]))⟩,
  ⟨⟨"pin_84", "out = hash(b\"abc\")\n",
    "wider", some "440920331", none, "", none⟩, some (.builtinType .hash (.bytes #[97, 98, 99]))⟩,
  ⟨⟨"pin_99", "out = b\"bc\" in b\"abcd\"\n",
    "shared", some "True", none, "", none⟩, none⟩,
  ⟨⟨"raw_to_binary_error", "out = \"é\"[1] in b\"\\xa9\"\n",
    "shared", none, none, "'in bytes' requires bytes or int as left operand, not string", none⟩, some (.bytesMembershipNeedle (Value.ofStringBytes #[169]))⟩,
  ⟨⟨"repr_59", r#"hello = bytes("hello, 世界")
goodbye = bytes("goodbye")
empty = bytes("")
nonprinting = bytes("\t\n\x7F\u200D")  # TAB, NEWLINE, DEL, ZERO_WIDTH_JOINER
out = repr(hello[:-1])
"#,
    "wider", some "\"b\\\"hello, 世\\\\xe7\\\\x95\\\"\"", none, "", none⟩, some (.builtinType (.stringRender .repr) (.bytes ("hello, 世".toUTF8.data ++ #[231, 149])))⟩,
  ⟨⟨"right_fault", r#"events = []
def mark(tag, v): events.append(tag); return v
def stop(): events.append(2); fail("right")
out = mark(1, 256) not in stop()
"#,
    "shared", none, some "[1, 2]", "fail: right", none⟩, some (.explicitFail ("fail: right".toUTF8.data))⟩,
  ⟨⟨"subscript_payload", r#"s = b"é\0"
out = (s[1] in b"\xa9", s[1:] in b"\xff\xa9\0\0", s[::-1] not in s, b"" in s[1:1])
"#,
    "shared", some "(True, True, True, True)", none, "", none⟩, none⟩,
  ⟨⟨"text_ordinal_error", "out = 97 in \"abc\"\n",
    "shared", none, none, "'in <string>' requires string as left operand, not int", none⟩, some (.stringMembershipNeedle (.scalar (.int 97)))⟩,
  ⟨⟨"wide_negative", "out = -18446744073709551616 not in b\"\"\n",
    "shared", none, none, "int in bytes: -18446744073709551616 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange (-18446744073709551616))⟩,
  ⟨⟨"wide_positive", "out = 18446744073709551616 in b\"\"\n",
    "shared", none, none, "int in bytes: 18446744073709551616 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange 18446744073709551616)⟩,
  ⟨⟨"width_after_both", r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, 256) not in mark(2, b"")
"#,
    "shared", none, some "[1, 2]", "int in bytes: 256 out of range (want value in unsigned 8-bit range)", none⟩, some (.bytesMembershipRange 256)⟩]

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

end Silmaril.Languages.Starlark.Frontend.Module.BinaryMembershipChecks

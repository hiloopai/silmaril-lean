module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BinarySubscriptChecks

open Lists Functions Modules

private structure Control where
  fixture : InlineDefinitionChecks.Fixture
  runtimeError : Option Lists.Error
  payload : Option (Array UInt8)

-- `pin_87` through `pin_96` reuse the unchanged definition of `goodbye`
-- and unchanged subscript operands, not the surrounding assert statements.
private def controls : List Control := [
  ⟨⟨"aug_read_then_rhs", r#"events = []
s = b"abc"
def stop(): events.append(1); fail("rhs")
s[0] += stop()
"#,
    "shared", none, some "[1]", "fail: rhs", none⟩, some (.explicitFail ("fail: rhs".toUTF8.data)), none⟩,
  ⟨⟨"binary_index", r#"out = b"\0\xED\xB0\x80"[1]
"#,
    "shared", some "b\"\\xed\"", none, "", none⟩, none, some #[237]⟩,
  ⟨⟨"binary_slice", r#"out = b"\0\xED\xB0\x80"[1:]
"#,
    "shared", some "b\"\\xed\\xb0\\x80\"", none, "", none⟩, none, some #[237, 176, 128]⟩,
  ⟨⟨"concat_129", r#"hello = bytes("hello, 世界")
def concat(x, y):
    return x + y
out = concat(hello[:-1], hello[-1:])
"#,
    "wider", some "b\"hello, 世界\"", none, "", none⟩, some (.scalarOperation (.binaryType .add)), none⟩,
  ⟨⟨"index_big", r#"out = b""[2147483648]
"#,
    "shared", none, none, "bytes index: 2147483648 out of range", none⟩, some (.bytesIndexOverflow 2147483648), none⟩,
  ⟨⟨"index_bool", r#"out = b"abc"[True]
"#,
    "shared", none, none, "bytes index: got bool, want int", none⟩, some (.indexType), none⟩,
  ⟨⟨"index_empty", r#"out = b""[-1]
"#,
    "shared", none, none, "index -1 out of range: empty bytes", none⟩, some (.indexRange (-1) 0), none⟩,
  ⟨⟨"index_fault_order", r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, b"")[mark(2, 2147483648)]
"#,
    "shared", none, some "[1, 2]", "bytes index: 2147483648 out of range", none⟩, some (.bytesIndexOverflow 2147483648), none⟩,
  ⟨⟨"index_max", r#"out = b"abc"[2147483647]
"#,
    "shared", none, none, "bytes index 2147483647 out of range [-3:2]", none⟩, some (.indexRange 2147483647 3), none⟩,
  ⟨⟨"index_min", r#"out = b"abc"[-2147483648]
"#,
    "shared", none, none, "bytes index -2147483648 out of range [-3:2]", none⟩, some (.indexRange (-2147483648) 3), none⟩,
  ⟨⟨"index_small", r#"out = b"abc"[-2147483649]
"#,
    "shared", none, none, "bytes index: -2147483649 out of range", none⟩, some (.bytesIndexOverflow (-2147483649)), none⟩,
  ⟨⟨"invalid_extra_colon", r#"out = b"abc"[::0:1]
"#,
    "invalid", none, none, "got ':', want ']'", some (.expected "']'")⟩, none, none⟩,
  ⟨⟨"invalid_open_index", r#"out = b"abc"[1
"#,
    "invalid", none, none, "got end of file, want ']'", some (.unclosedDelimiter "]")⟩, none, none⟩,
  ⟨⟨"invalid_open_slice", r#"out = b"abc"[1:
"#,
    "invalid", none, none, "got end of file, want primary expression", some (.unclosedDelimiter "]")⟩, none, none⟩,
  ⟨⟨"length_not_iteration_budget", r#"s = bytes("a" * 2049)
out = (len(s[1:]), len(s[::-2]), s[2048] == b"a")
"#,
    "shared", some "(2048, 1025, True)", none, "", none⟩, none, none⟩,
  ⟨⟨"negative_clip", r#"out = b"abc"[100:-100:-1]
"#,
    "shared", some "b\"cba\"", none, "", none⟩, none, some #[99, 98, 97]⟩,
  ⟨⟨"negative_default", r#"out = b"abc"[::-1]
"#,
    "shared", some "b\"cba\"", none, "", none⟩, none, some #[99, 98, 97]⟩,
  ⟨⟨"negative_explicit", r#"out = b"abc"[:-1:-1]
"#,
    "shared", some "b\"\"", none, "", none⟩, none, some #[]⟩,
  ⟨⟨"negative_high_stop", r#"out = b"abc"[2:100:-1]
"#,
    "shared", some "b\"\"", none, "", none⟩, none, some #[]⟩,
  ⟨⟨"negative_low_start", r#"out = b"abc"[-100::-1]
"#,
    "shared", some "b\"\"", none, "", none⟩, none, some #[]⟩,
  ⟨⟨"nested_guard", r#"events = []
xs = [1]
def note(tag, v): events.append(tag); return v
def f():
  for x in xs:
    for y in xs:
      return note(1, b"abc")[note(2, x):note(3, y):note(4, 0)]
out = f()
"#,
    "shared", none, some "[1, 2, 3, 4]", "zero is not a valid slice step", none⟩, some (.zeroSliceStride), none⟩,
  ⟨⟨"opaque_payload", r#"s = b"\0\xED\xB0\x80"
out = (s[0] == b"\0", s[1] == b"\xed", s[1:] == b"\xed\xb0\x80", s[::-1] == b"\x80\xb0\xed\0", len(s[1]), type(s[1]), type(s[1:]))
"#,
    "shared", some "(True, True, True, True, 1, \"bytes\", \"bytes\")", none, "", none⟩, none, none⟩,
  ⟨⟨"operand_fault", r#"events = []
def mark(tag, v): events.append(tag); return v
def stop(tag): events.append(tag); fail("stop")
out = mark(1, b"abc")[mark(2, True):stop(3):mark(4, 0)]
"#,
    "shared", none, some "[1, 2, 3]", "fail: stop", none⟩, some (.explicitFail ("fail: stop".toUTF8.data)), none⟩,
  ⟨⟨"pin_72", r#"out = b"\x7f" < b"\x80"
"#,
    "wider", some "True", none, "", none⟩, some (.comparisonType (.bytes #[127]) (.bytes #[128])), none⟩,
  ⟨⟨"pin_84", r#"out = hash(b"abc")
"#,
    "wider", some "440920331", none, "", none⟩, some (.builtinType .hash (.bytes #[97,98,99])), none⟩,
  ⟨⟨"pin_87", r#"goodbye = bytes("goodbye")
out = goodbye[0] == b"g"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_88", r#"goodbye = bytes("goodbye")
out = goodbye[-1] == b"e"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_89", r#"goodbye = bytes("goodbye")
out = goodbye[100]
"#,
    "shared", none, none, "bytes index 100 out of range [-7:6]", none⟩, some (.indexRange 100 7), none⟩,
  ⟨⟨"pin_92", r#"goodbye = bytes("goodbye")
out = goodbye[:4] == b"good"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_93", r#"goodbye = bytes("goodbye")
out = goodbye[4:] == b"bye"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_94", r#"goodbye = bytes("goodbye")
out = goodbye[::2] == b"gobe"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_95", r#"goodbye = bytes("goodbye")
out = goodbye[3:4] == b"d"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_96", r#"goodbye = bytes("goodbye")
out = goodbye[4:4] == b""
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"pin_99", r#"out = b"bc" in b"abcd"
"#,
    "shared", some "True", none, "", none⟩, none, none⟩,
  ⟨⟨"reached_empty", r#"s = b""
out = (type(s[::-1]), len(s[::-1]), s[::-1] == b"")
"#,
    "shared", some "(\"bytes\", 0, True)", none, "", none⟩, none, none⟩,
  ⟨⟨"repr_59", r#"hello = bytes("hello, 世界")
goodbye = bytes("goodbye")
empty = bytes("")
nonprinting = bytes("\t\n\x7F\u200D")  # TAB, NEWLINE, DEL, ZERO_WIDTH_JOINER
out = repr(hello[:-1])
"#,
    "wider", some "\"b\\\"hello, 世\\\\xe7\\\\x95\\\"\"", none, "", none⟩, some (.builtinType (.stringRender .repr) (.bytes ("hello, 世".toUTF8.data ++ #[231, 149]))), none⟩,
  ⟨⟨"slice_max_stride", r#"out = b"abc"[::2147483647]
"#,
    "shared", some "b\"a\"", none, "", none⟩, none, some #[97]⟩,
  ⟨⟨"slice_min_stride", r#"out = b"abc"[::-2147483648]
"#,
    "shared", some "b\"c\"", none, "", none⟩, none, some #[99]⟩,
  ⟨⟨"slice_none", r#"out = b"abc"[None:None:None]
"#,
    "shared", some "b\"abc\"", none, "", none⟩, none, some #[97, 98, 99]⟩,
  ⟨⟨"slice_order", r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, b"ab")[mark(2, True):mark(3, "bad"):mark(4, 0)]
"#,
    "shared", none, some "[1, 2, 3, 4]", "zero is not a valid slice step", none⟩, some (.zeroSliceStride), none⟩,
  ⟨⟨"slice_start_before_stop", r#"out = b"abc"[True:2147483648:1]
"#,
    "shared", none, none, "invalid start index: got bool, want int", none⟩, some (.sliceStartType (.scalar (.bool true))), none⟩,
  ⟨⟨"slice_start_big", r#"out = b"abc"[2147483648:True:1]
"#,
    "shared", none, none, "invalid start index: 2147483648 out of range", none⟩, some (.stringSliceStartOverflow 2147483648), none⟩,
  ⟨⟨"slice_stop_big", r#"out = b"abc"[0:2147483648:1]
"#,
    "shared", none, none, "invalid end index: 2147483648 out of range", none⟩, some (.stringSliceStopOverflow 2147483648), none⟩,
  ⟨⟨"slice_stride_big", r#"out = b"abc"[True:False:2147483648]
"#,
    "shared", none, none, "invalid slice step: 2147483648 out of range", none⟩, some (.stringSliceStrideOverflow 2147483648), none⟩,
  ⟨⟨"slice_stride_type", r#"out = b"abc"[True:1.0:False]
"#,
    "shared", none, none, "invalid slice step: got bool, want int", none⟩, some (.sliceStrideType (.scalar (.bool false))), none⟩,
  ⟨⟨"slice_success_order", r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, b"abc")[mark(2, None):mark(3, None):mark(4, -1)] == b"cba"
"#,
    "shared", some "True", some "[1, 2, 3, 4]", "", none⟩, none, none⟩,
  ⟨⟨"slice_write", r#"item = b"abc"
item[0] = b"a"
"#,
    "shared", none, none, "bytes value does not support item assignment", none⟩, some (.assignmentTarget), none⟩,
  ⟨⟨"str_51", r#"hello = bytes("hello, 世界")
out = str(hello[:-1])
"#,
    "wider", some "\"hello, 世��\"", none, "", none⟩, some (.builtinType (.stringRender .str) (.bytes ("hello, 世".toUTF8.data ++ #[231, 149]))), none⟩,
  ⟨⟨"text_vs_bytes", r#"out = (type(b"é"[1]), type("é"[1]), b"é"[1] == "é"[1], len(b"é"[1]))
"#,
    "shared", some "(\"bytes\", \"string\", False, 1)", none, "", none⟩, none, none⟩,
  ⟨⟨"wider_iteration", r#"out = list(b"abc"[1:])
"#,
    "shared", none, none, "list: for parameter 1: got bytes, want iterable", none⟩, some (.builtinType .list (.bytes #[98,99])), none⟩]

def fixtures : List InlineDefinitionChecks.Fixture := controls.map (·.fixture)

private def render (state : State) (value : Lists.Value) : Option String := do
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (control : Control) : Bool := Id.run do
  let fixture := control.fixture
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
  let result := (reached.bindingValue (globalSlot "out")).toOption
  let outOK := if (fixture.category == "wider" || control.runtimeError.isSome) then result.isNone
    else if let some bytes := control.payload then result == some (.bytes bytes)
    else (result >>= render reached) == fixture.result
  return decide (error = control.runtimeError.map Modules.Error.runtime) && outOK &&
    state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel &&
    ((reached.bindingValue (globalSlot "events")).toOption >>= render reached) == fixture.events

set_option maxRecDepth 8192 in
#guard ((controls.filter (fun control => !check control)).map (·.fixture.name)) == []

end Silmaril.Languages.Starlark.Frontend.Module.BinarySubscriptChecks

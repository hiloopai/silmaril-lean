module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BytesConstructionChecks

open Lists Functions Modules

structure Control where
  oracle : InlineDefinitionChecks.Fixture
  fault : Option Lists.Error := none

private def succeeds (name source out : String) (events : Option String := none) : Control :=
  ⟨⟨name, source, "shared", some out, events, "", none⟩, none⟩

private def fails (name source message : String) (error : Lists.Error)
    (events : Option String := none) : Control :=
  ⟨⟨name, source, "shared", none, events, message, none⟩, some error⟩

private def wider (name source : String) (result : Option String) (message : String)
    (error : Lists.Error) : Control :=
  ⟨⟨name, source, "wider", result, none, message, none⟩, some error⟩

private def int (i : Int) : Lists.Value := .scalar (.int i)

private def mark := "events = []\ndef mark(n, v):\n    events.append(n)\n    return v\n"

private def nestedGuards := "xs = [65, 300]\ndef f(values):\n    for x in values:\n        for y in values:\n            return bytes(values)\nout = f(xs)\n"

/-- Lines 6–9 are original statements. `pin_*` comparisons and failure
probes keep the operands of the original assert calls, not the harness. -/
def controls : List Control := [
  succeeds "pin_assign" r#"hello = bytes("hello, 世界")
goodbye = bytes("goodbye")
empty = bytes("")
nonprinting = bytes("\t\n\x7F\u200D")  # TAB, NEWLINE, DEL, ZERO_WIDTH_JOINER
out = (type(hello), len(hello), len(goodbye), len(empty), nonprinting == b"\t\n\x7F\u200D")
"# "(\"bytes\", 13, 7, 0, True)",
  succeeds "pin_10" "out = bytes(\"hello, 世界\"[:-1]) == b\"hello, 世��\"\n" "True",
  succeeds "pin_13" "out = bytes([65, 66, 67]) == b\"ABC\"\n" "True",
  succeeds "pin_14" "out = bytes((65, 66, 67)) == b\"ABC\"\n" "True",
  succeeds "pin_15" "out = bytes([0xf0, 0x9f, 0x98, 0xbf]) == b\"😿\"\n" "True",
  fails "pin_16" "out = bytes([300])\n" "bytes: at index 0, 300 out of range (want value in unsigned 8-bit range)"
    (.bytesElementRange 0 300),
  fails "pin_18" "out = bytes([b\"a\"])\n" "bytes: at index 0, got bytes, want int" (.bytesElementType 0 (.bytes #[97])),
  fails "pin_20" "out = bytes(1)\n" "bytes: got int, want string, bytes, or iterable of ints" (.builtinType .bytesConvert (int 1)),
  succeeds "pin_150" r#"hello = bytes("hello, 世界")
out = bytes([104, 101, 108, 108, 111, 44, 32, 228, 184, 150, 231, 149, 140]) == hello
"# "True",
  succeeds "binary_identity" r#"out = (bytes(b"\xED\xB0\x80\0") == b"\xED\xB0\x80\0", bytes(b"") == b"")
"# "(True, True)",
  succeeds "raw_repair" r#"out = bytes("é"[0] + "é"[1]) == b"é"
"# "True",
  succeeds "raw_malformed" r#"converted = bytes("\uD000"[0] + "\u0c00"[1:] + "é"[0] + "\0" + "😿"[:3] + "X" + "�")
out = (converted == b"����\0���X�", len(converted), type(converted))
"# "(True, 26, \"bytes\")",
  succeeds "raw_cross_boundary" r#"out = bytes("é"[0] + "😿"[:3] + "é"[1] + "\0" + "�") == b"�😩\0�"
"# "True",
  succeeds "integer_bounds" r#"out = bytes([0, 127, 128, 255]) == b"\0\177\200\377"
"# "True",
  succeeds "empty_sequences" "out = (bytes([]) == b'', bytes(()) == b'')\n" "(True, True)",
  succeeds "late_alias" r#"events = []
xs = [65]
def give(values):
    values.append(66)
    events.append(1)
    return values
saved = bytes
out = (saved(*[give(xs)], **{}) == b"AB", xs)
"# "(True, [65, 66])" (some "[1]"),
  fails "keywords_before_arity" (mark ++ "out = bytes(mark(1,[300]), mark(2,0), x=mark(3,0))\n")
    "bytes does not accept keyword arguments" (.builtinKeyword .bytesConvert "x") (some "[1, 2, 3]"),
  fails "operand_fault" (mark ++ "out = bytes(mark(1,[300]), mark(2,0)//0, x=mark(3,0))\n")
    "floored division by zero" (.scalarOperation (.zeroDivisor .floorDiv)) (some "[1, 2]"),
  fails "spread_fault" "kwargs = {0: 0}\nout = bytes(*[1, 2], **kwargs)\n"
    "keywords must be strings, not int" (.keywordMustBeString (int 0)),
  fails "arity_zero" "out = bytes()\n" "bytes: got 0 arguments, want exactly 1" (.builtinArity .bytesConvert 1 1 0),
  fails "arity_many" "out = bytes([300], 2)\n" "bytes: got 2 arguments, want exactly 1" (.builtinArity .bytesConvert 1 1 2),
  fails "bool_element" "out = bytes([0, True, 300])\n" "bytes: at index 1, got bool, want int" (.bytesElementType 1 (.scalar (.bool true))),
  fails "float_element" "out = bytes([1.0])\n" "bytes: at index 0, got float, want int"
    (.bytesElementType 0 (.scalar (.float 0x3ff0000000000000))),
  fails "negative_element" "out = bytes([-1])\n" "bytes: at index 0, -1 out of range (want value in unsigned 8-bit range)"
    (.bytesElementRange 0 (-1)),
  fails "big_element" "out = bytes([0, 18446744073709551616])\n"
    "bytes: at index 1, 18446744073709551616 out of range (want value in unsigned 8-bit range)"
    (.bytesElementRange 1 18446744073709551616),
  fails "guard_fault" nestedGuards "bytes: at index 1, 300 out of range (want value in unsigned 8-bit range)" (.bytesElementRange 1 300),
  succeeds "limit_eof" "out = len(bytes([255]*1024))\n" "1024",
  fails "reached_limit_item" "out = bytes([0]*1023 + [300, 301])\n"
    "bytes: at index 1023, 300 out of range (want value in unsigned 8-bit range)" (.bytesElementRange 1023 300),
  wider "limit_live" "out = len(bytes([255]*1025))\n" (some "1025") "" (.bytesWorkLimit 1024),
  wider "wide_cutoff" "out = len(bytes([0]*1024 + [300]))\n" none
    "bytes: at index 1024, 300 out of range (want value in unsigned 8-bit range)" (.bytesWorkLimit 1024),
  wider "wide_elem_ords" "out = bytes(\"é\".elem_ords())\n" (some "b\"é\"") ""
    (.builtinType .bytesConvert (.stringElemOrds "é".toUTF8.data)),
  wider "wide_codepoints" "out = bytes(\"\".codepoints())\n" (some "b\"\"") ""
    (.builtinType .bytesConvert (.stringCodepoints false #[])),
  succeeds "wide_hash" "out = hash(bytes(\"abc\"))\n" "440920331",
  succeeds "wide_repr" "out = repr(bytes(\"abc\"))\n" "\"b\\\"abc\\\"\""]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let printed ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← printed.stringBytes?⟩

private def check (control : Control) : Bool := Id.run do
  let fixture := control.oracle
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let caller : State := ({ iterators := [0, 0, 91] } : State).write scratch (int 91)
  let (state, error) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error (.runtime fault) state => (state, some fault)
    | .error _ state => (state, some .notIterable)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let reachedView := if fixture.name == "guard_fault" then render reached "xs" == some "[65, 300]" else true
  let result := if error.isNone then render reached "out" == fixture.result
    else (reached.bindingValue (globalSlot "out")).toOption.isNone
  return decide (error = control.fault) && result && reachedView && render reached "events" == fixture.events &&
    state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some (int 91)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
#guard (controls.filter (fun fixture => !check fixture)).map (·.oracle.name) == []

end Silmaril.Languages.Starlark.Frontend.Module.BytesConstructionChecks

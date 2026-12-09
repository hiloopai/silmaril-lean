module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BinaryStrChecks

open Lists Functions Modules

private def display (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (source : String) (value : Option Lists.Value) (events : Option String := none)
    (fault : Option Lists.Error := none) (xs : Option String := none) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 44)
  let caller := ({ iterators := [91, 91] } : State).write scratch sentinel
  let (state, error) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  return decide (error = fault.map Modules.Error.runtime) &&
    (reached.bindingValue (globalSlot "out")).toOption == value &&
    display reached "events" == events && display reached "xs" == xs &&
    state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel

-- Unchanged bytes.star:6–9, with the calls at 50–55 isolated from the assertion host.
private def corpusPrefix : String := r#"hello = bytes("hello, 世界")
goodbye = bytes("goodbye")
empty = bytes("")
nonprinting = bytes("\t\n\x7F\u200D")  # TAB, NEWLINE, DEL, ZERO_WIDTH_JOINER
"#

#guard check (corpusPrefix ++ "out = str(hello)\n") (some (.string "hello, 世界"))
#guard check (corpusPrefix ++ "out = str(hello[:-1])\n") (some (.string "hello, 世��"))
#guard check (corpusPrefix ++ "out = str(goodbye)\n") (some (.string "goodbye"))
#guard check (corpusPrefix ++ "out = str(empty)\n") (some (.string ""))
#guard check (corpusPrefix ++ "out = str(nonprinting)\n") (some (.string "\t\n\x7f\u200d"))
#guard check (corpusPrefix ++ "out = str(b\"\\xED\\xB0\\x80\")\n") (some (.string "���"))

#guard check r#"f = str
out = f(b"\0\x80é\xef\xbf\xbd\xf0\x9f\x98\xbf\xc0\xaf\0")
"# (some (.string "\x00�é�😿��\x00"))

-- Ordinary raw strings retain their bytes, even though binary str replaces them.
#guard check "out = ord(str(\"é\"[1])) == 65533 and len(str(\"é\"[1])) == 1\n" (some (.scalar (.bool true)))
#guard check "out = len(str(b\"é\"[1]))\n" (some (.scalar (.int 3)))

#guard check r#"events = []
def mark(tag, value): events.append(tag); return value
out = str(*mark(1, [b"\xff\0"]), **mark(2, {}))
"# (some (.string "�\x00")) (some "[1, 2]")

#guard check r#"events = []
xs = [1]
def mark(tag, value): events.append(tag); return value
def f():
  for a in xs:
    for b in xs:
      return str(mark(a + b, b"\0"), mark(3, b"x"), q=mark(4, None))
out = f()
"# none (some "[2, 3, 4]") (some (.builtinKeyword (.stringRender .str) "q")) (some "[1]")

#guard check r#"events = []
def mark(tag, value): events.append(tag); return value
def stop(): events.append(2); fail("operand")
out = str(mark(1, b"\0"), q=stop(), z=mark(3, b"x"))
"# none (some "[1, 2]") (some (.explicitFail "fail: operand".toUTF8.data))

#guard check "out = repr(b\"\\0\")\n" (some (.string "b\"\\x00\""))
#guard check "out = str([b\"\\0\"])\n" none none (some (.builtinType (.stringRender .str) (.bytes #[0])))
#guard check "out = fail(b\"\\0\")\n" none none (some (.builtinType (.stringRender .str) (.bytes #[0])))

private def atLimit := (Array.replicate 21845 (255 : UInt8)).push 0

#guard match Builtins.BinaryStr.convert atLimit with
  | .ok (.string text) => text.utf8ByteSize == 65536 && text.toUTF8.data.back? == some 0
  | _ => false

#guard match Builtins.BinaryStr.convert ((atLimit.push 255) ++ "😿".toUTF8.data) with
  | .error (.sequenceSizeLimit 65543) => true
  | _ => false

-- The literal renderer preserves valid printables, escapes valid
-- non-printables as scalars, and escapes each malformed byte separately.
#guard check r#"out = repr(b"\xe7\x95\x8c\xe7\x95\u200d\xef\xbf\xbd\xed\xb0\x80")
"# (some (.string "b\"界\\xe7\\x95\\u200d�\\xed\\xb0\\x80\""))
#guard check "out = repr(\"é\"[0])\n" (some (.string "\"\\xc3\""))
#guard check "out = repr([b\"\\0\"])\n" none none (some (.builtinType (.stringRender .repr) (.bytes #[0])))

#guard check r#"events = []
xs = [1]
def mark(tag, value): events.append(tag); return value
def f():
  for a in xs:
    for b in xs:
      return repr(mark(a + b, b"\0"), mark(3, b"x"), q=mark(4, None))
out = f()
"# none (some "[2, 3, 4]") (some (.builtinKeyword (.stringRender .repr) "q")) (some "[1]")

private def reprAtLimit := (Array.replicate 16383 (255 : UInt8)).push 65

#guard match Builtins.BinaryRepr.render reprAtLimit with
  | .ok (.string text) => text.utf8ByteSize == 65536 && text.toUTF8.data.back? == some 34
  | _ => false

#guard match Builtins.BinaryRepr.render (reprAtLimit.push 0) with
  | .error (.sequenceSizeLimit 65540) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.BinaryStrChecks

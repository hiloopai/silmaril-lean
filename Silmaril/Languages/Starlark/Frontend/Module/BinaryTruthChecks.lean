module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BinaryTruthChecks

open Lists Functions Modules

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (source : String) (value : Option String) (events : Option String := none)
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
  let outOK := if fault.isSome then (reached.bindingValue (globalSlot "out")).toOption.isNone
    else render reached "out" == value
  return decide (error = fault.map Modules.Error.runtime) && outOK &&
    render reached "events" == events && render reached "xs" == xs &&
    state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel

-- Exact assignments from the pin, then the operands of `bytes.star:44–46`
-- without the host-only assertions. The first two need a `bool` wrapper.
#guard check r#"hello = bytes("hello, 世界")
goodbye = bytes("goodbye")
empty = bytes("")
nonprinting = bytes("\t\n\x7F\u200D")  # TAB, NEWLINE, DEL, ZERO_WIDTH_JOINER
out = (bool(hello), bool(goodbye), not empty)
"# (some "(True, True, True)")

#guard check r#"raw = "é"[1:]
out = (bool(b"\0"), bool(b"\xff"), bool(b"\xed\xb0\x80"), bool(b""), bool(raw), bool(""), bool("\0"), not b"\0", not b"")
"# (some "(True, True, True, False, True, False, True, False, True)")

#guard check r#"out = (bool(bytes([0])), bool(bytes([])), bool(b"é"[1]), bool(b"é"[1:1]), bool(b"\xff"[::-1]))
"# (some "(True, False, True, False, True)")

#guard check r#"events = []
def mark(tag, v): events.append(tag); return v
x = mark(1, b"\xff") or mark(2, None)
y = mark(3, b"") and mark(4, None)
z = mark(5, b"\0") and mark(6, b"\x80")
w = mark(7, b"") or mark(8, "fallback")
out = (x == b"\xff", y == b"", z == b"\x80", type(x), type(y), w)
"# (some "(True, True, True, \"bytes\", \"bytes\", \"fallback\")") (some "[1, 3, 5, 6, 7, 8]")

#guard check r#"events = []
def mark(tag, v): events.append(tag); return v
def f(test):
  if test:
    return mark(2, 10)
  else:
    return mark(4, 20)
out = (f(mark(1, b"\0")), f(mark(3, b"")), mark(6, 30) if mark(5, b"\xff") else mark(9, 0))
"# (some "(10, 20, 30)") (some "[1, 2, 3, 4, 5, 6]")

#guard check r#"events = []
def mark(i, v): events.append(i); return v
out = [tag for tag, flag in [(1, b"\0"), (2, b""), (3, b"\xff")] if mark(tag, flag)]
"# (some "[1, 3]") (some "[1, 2, 3]")

#guard check r#"out = (any([b"", b"\xff"]), any((b"", b"")), all([b"\0", b"\x80"]), all((b"\0", b"")), all([]), any([]))
"# (some "(True, False, True, False, True, False)")

#guard check r#"events = []
xs = [1]
def mark(tag, v): events.append(tag); return v
def stop(): events.append(3); fail("reached")
def f():
  for a in xs:
    for b in xs:
      if mark(a + b, b"\0"):
        return stop()
out = f()
"# none (some "[2, 3]") (some (.explicitFail "fail: reached".toUTF8.data)) (some "[1]")

#guard check r#"events = []
def stop(): events.append(1); fail("left")
def mark(): events.append(2); return True
out = stop() and mark()
"# none (some "[1]") (some (.explicitFail "fail: left".toUTF8.data))

#guard check r#"events = []
def mark(tag, v): events.append(tag); return v
out = bool(mark(1, b""), mark(2, b"x"), q=mark(3, b"y"))
"# none (some "[1, 2, 3]") (some (.builtinKeyword .bool "q"))

#guard check "out = any(b\"a\")\n" none none (some (.builtinType .any (.bytes #[97])))
#guard check "out = all(b\"\")\n" none none (some (.builtinType .all (.bytes #[])))
#guard check "out = list(b\"a\")\n" none none (some (.builtinType .list (.bytes #[97])))

end Silmaril.Languages.Starlark.Frontend.Module.BinaryTruthChecks

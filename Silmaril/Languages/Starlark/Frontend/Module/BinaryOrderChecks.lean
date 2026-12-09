module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.BinaryOrderChecks

open Lists Functions Modules

private def observe (source : String) (result : Option String) (fault : Option Lists.Error := none)
    (events xs : Option String := none) : Bool := Id.run do
  let .ok file := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Resolve.resolve file.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let saved : Lists.Value := .scalar (.int 44)
  let caller := ({ iterators := [91, 91], reports := some #[#[0, 255]] } : State).write scratch saved
  let (err, state) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (none, state)
    | .error e state => (some e, state)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let display := fun name => do
    let value ← (reached.bindingValue (globalSlot name)).toOption
    let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
    String.fromUTF8? ⟨← rendered.stringBytes?⟩
  decide (err = fault.map Modules.Error.runtime) && display "out" == result &&
    display "events" == events && display "xs" == xs && state.iterators == caller.iterators &&
    state.reports == caller.reports && (state.bindingValue scratch).toOption == some saved

#guard observe r#"def run(a,b): return (a < b, a <= b, a > b, a >= b, a == b, a != b)
out = (run(b"abc", b"abd"), run(b"abc", b"abcd"), run(b"\x7f", b"\x80"), run(b"", b""))
"# (some "((True, True, False, False, False, True), (True, True, False, False, False, True), (True, True, False, False, False, True), (False, True, False, True, True, False))")

#guard observe r#"out = (b"\0" > b"", b"\xff" < b"\0abc", b"\xed\xb0\x80" < b"\xef\xbf\xbd", b"\xc3" != "é"[0], b"" == "", "é"[0] > "a")
"# (some "(True, False, True, True, False, True)")

#guard observe r#"events = []
xs = [1]
def mark(tag, v): events.append(tag); return v
def f():
  for a in xs:
    for b in xs:
      return mark(a, b"\xc3") >= mark(a + b, "é"[0])
out = f()
"# none (some (.comparisonType (.bytes #[195]) (Value.ofStringBytes #[195]))) (some "[1, 2]") (some "[1]")

#guard observe r#"events = []
def mark(tag, v): events.append(tag); return v
def stop(tag): events.append(tag); fail("operand")
out = stop(1) < mark(2, b"")
"# none (some (.explicitFail "fail: operand".toUTF8.data)) (some "[1]")

#guard observe r#"events = []
def mark(tag, v): events.append(tag); return v
def stop(tag): events.append(tag); fail("operand")
out = mark(1, "") <= stop(2)
"# none (some (.explicitFail "fail: operand".toUTF8.data)) (some "[1, 2]")

#guard observe "out = [b'a'] < [b'b']\n" none (some (.comparisonType (.bytes #[97]) (.bytes #[98])))
#guard observe "out = (b'a',) >= (b'a',)\n" none (some (.comparisonType (.bytes #[97]) (.bytes #[97])))

end Silmaril.Languages.Starlark.Frontend.Module.BinaryOrderChecks

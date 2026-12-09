module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.PostfixFieldChecks

open Lists Functions Modules

-- Same postfix suffix in a statement, a bare operand, or a chain. Only the
-- module field opt-in admits the previously unbound name.
#guard match parseFileUtf8With .legacy "None.audit_field(1)\n".toUTF8 with
  | .error ⟨.unsupported .attribute, span⟩ => span == ⟨⟨4, 1, 5⟩, ⟨5, 1, 6⟩⟩
  | _ => false

#guard match parseFileUtf8WithFields .legacy "None.audit_field(1)\n".toUTF8 with
  | .ok [⟨_, .evalCall (.call call (.scalarOp field (.select (.unbound "audit_field")) [_]) _)⟩] =>
    call == ⟨⟨0, 1, 1⟩, ⟨19, 1, 20⟩⟩ && field == ⟨⟨0, 1, 1⟩, ⟨16, 1, 17⟩⟩
  | _ => false

#guard match parseFileUtf8WithFields .legacy "#雪\r\nout = \"é\".audit_field(\r\n  \"世\",\r\n).next()\r\n".toUTF8 with
  | .ok [⟨_, .assignCall "out" (.call outer (.scalarOp next (.select (.unbound "next"))
      [.call inner (.scalarOp field (.select (.unbound "audit_field")) [_]) _]) _)⟩] =>
    outer == ⟨⟨12, 2, 7⟩, ⟨49, 4, 9⟩⟩ && next == ⟨⟨12, 2, 7⟩, ⟨47, 4, 7⟩⟩ &&
    inner == ⟨⟨12, 2, 7⟩, ⟨42, 4, 2⟩⟩ && field == ⟨⟨12, 2, 7⟩, ⟨28, 2, 22⟩⟩
  | _ => false

private def display (s : State) (name : String) : Option String := do
  let v ← (s.bindingValue (globalSlot name)).toOption
  let reprValue ← (Builtins.stringRenderIn s.heap .repr v).toOption
  String.fromUTF8? ⟨← reprValue.stringBytes?⟩

private def observe (source : String) (fault : Option Lists.Error) (events xs out : Option String) : Bool := Id.run do
  let .ok parsed := parseUtf8WithFields .legacy source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let slot := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 44)
  let caller := ({ iterators := [91, 91] } : State).write slot sentinel
  let (error, state) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (none, state)
    | .error e state => (some e, state)
  let reached := { state with slots := (enter resolved.source caller).slots }
  error == fault.map Modules.Error.runtime && display reached "events" == events &&
    display reached "xs" == xs && display reached "out" == out &&
    state.iterators == caller.iterators && (state.bindingValue slot).toOption == some sentinel

private def miss : Lists.Error := .missingAttribute (.scalar .none) "audit_field"

#guard observe "out = None.audit_field\n" (some miss) none none none

#guard observe r#"events = []
def mark(tag, v): events.append(tag); return v
out = mark(1, None).audit_field(*mark(2, 3), **mark(3, []))
"# (some miss) (some "[1]") none none

#guard observe r#"events = []
def receiver(): events.append(1); fail("receiver")
out = receiver().audit_field(fail("argument"))
"# (some (.explicitFail "fail: receiver".toUTF8.data)) (some "[1]") none none

#guard observe r#"events = []
xs = [1]
def mark(tag, v): events.append(tag); return v
def f():
  for a in xs:
    for b in xs:
      return mark(a + b, None).audit_field(mark(3, 0))
out = f()
"# (some miss) (some "[2]") (some "[1]") none

#guard observe r#"events = []
xs = []
def mark(tag, v): events.append(tag); return v
mark(1, xs).append(mark(2, 4))
out = xs
"# none (some "[1, 2]") (some "[4]") (some "[4]")

-- An ordinary producer, not an implementation of any host fields.
private def graph : Array Loader.TextEntry := #[(⟨"value = None\n".toUTF8, []⟩),
  ⟨"load(\"values.star\", \"value\")\nvalue.audit_field(fail(\"argument\"))\n".toUTF8, [("values.star", 0)]⟩]

#guard match Loader.prepareWithFields .legacy graph with
  | .ok prepared => match prepared.load 1 with
    | .error (.initialization 1 (.runtime (.missingAttribute (.scalar .none) "audit_field"))) _ => true
    | _ => false
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.PostfixFieldChecks

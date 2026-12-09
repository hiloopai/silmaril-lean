module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.RecursiveCallCatchChecks

open Lists Functions Modules

private def profile : Lowering.Resolve.Profile := {host := [.catchError], print := true}
private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩

private def run (source : String) (enabled : Bool) := do
  let parsed ← parseUtf8WithBareTupleValues file source.toUTF8
  pure (Resolve.runModule parsed.toCommands (fun _ => none)
    {recursiveCallDiagnostic := enabled, printTrace := some #[]} #[] profile)

private def direct : Bool := Id.run do
  let setup := "def mark():\n    print(\"operand\")\n    return 1\ndef real_name(x):\n    print(\"body\")\n    return alias(mark(), mark())\nalias = real_name\ndef entry():\n    return alias(0)\n"
  let caught := setup ++ "message = catch(entry)\nprint(\"after\")\n"
  let .ok (.ok (.ok published state)) := run caught true | return false
  let .ok (.ok (.error (.runtime (.recursiveCall off)) stopped)) := run caught false | return false
  let .ok (.ok (.error (.runtime (.recursiveCall raw)) uncaught)) := run (setup ++ "entry()\n") true | return false
  let events := #["body".toUTF8.data, "operand".toUTF8.data, "operand".toUTF8.data]
  return off == raw && published.exports.lookup "message" == some (.string "function real_name called recursively") &&
    state.printTrace == some (events.push "after".toUTF8.data) && stopped.printTrace == some events &&
    uncaught.printTrace == some events

private def distinct : Bool := Id.run do
  let source := "def make():\n    return lambda k: k()\nfirst = make()\nsecond = make()\ndef other():\n    return second(lambda: 9)\ndef entry():\n    return first(other)\nmessage = catch(entry)\n"
  let .ok (.ok (.ok published state)) := run source true | return false
  let some (.function a) := published.exports.lookup "first" | return false
  let some (.function b) := published.exports.lookup "second" | return false
  let .ok f _ := getClosure a state | return false
  let .ok g _ := getClosure b state | return false
  return a != b && f.declaration == g.declaration &&
    published.exports.lookup "message" == some (.string "function lambda called recursively")

private def rejectsInventedNames : Bool := Id.run do
  let unnamed : Declaration := ⟨{}, [], [], .total (.ret (.scalar .none)), none, false⟩
  let fakeLambda := {unnamed with sourceName := some "lambda"}
  let longName := {unnamed with sourceName := some (String.ofList (List.replicate 129 'a'))}
  let observe := Builtins.Catch.linkedErrorBytes? #[unnamed, fakeLambda, longName] {recursiveCallDiagnostic := true}
  return ([0, 1, 2, 3] : List Nat).all fun i => (observe (.recursiveCall i)).isNone

#guard direct
#guard distinct
#guard rejectsInventedNames

end Silmaril.Languages.Starlark.Frontend.Module.RecursiveCallCatchChecks

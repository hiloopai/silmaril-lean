module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.FrozenListIndexChecks

open Lists Functions Modules

private def config : Lowering.Resolve.Profile := {host := [.freeze, .catchError], print := true}
private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩

private def run (source : String) (enabled : Bool) := do
  let parsed ← parseUtf8WithBareTupleValues file source.toUTF8
  pure (Resolve.runModule parsed.toCommands (fun _ => none)
    {frozenListIndexDiagnostic := enabled, printTrace := some #[]} #[] config)

private def fixture (index rhs call : String) : String :=
  "target = _freeze([7])\nalias = target\ndef mark():\n    print(\"rhs\")\n    return " ++ rhs ++
  "\ndef store():\n    target[" ++ index ++ "] += mark()\n" ++ call

private def caught : Bool := Id.run do
  let source := fixture "0" "3" "message = catch(store)\nprint(\"after\")\n"
  let .ok (.ok (.ok published state)) := run source true | return false
  let some (.list address) := published.exports.lookup "alias" | return false
  let .ok (.ok (.error (.runtime (.frozen disabled)) reached)) := run source false | return false
  return published.exports.lookup "target" == some (.list address) &&
    published.exports.lookup "message" == some (.string "cannot assign to element of frozen list") &&
    state.heap[address]? == some ⟨.list [.scalar (.int 7)], true⟩ &&
    state.printTrace == some #["rhs".toUTF8.data, "after".toUTF8.data] && state.frozenListIndexDiagnostic &&
    reached.heap[disabled]? == some ⟨.list [.scalar (.int 7)], true⟩ &&
    reached.printTrace == some #["rhs".toUTF8.data] && !reached.frozenListIndexDiagnostic

private def uncaught : Bool := Id.run do
  let source := fixture "-1" "4" "store()\n"
  let .ok (.ok (.error (.runtime (.frozenListIndex address)) reached)) := run source true | return false
  let badIndex := fixture "2" "4" "catch(store)\n"
  let .ok (.ok (.error (.runtime (.indexRange 2 1)) earlier)) := run badIndex true | return false
  return reached.heap[address]? == some ⟨.list [.scalar (.int 7)], true⟩ &&
    reached.printTrace == some #["rhs".toUTF8.data] && earlier.printTrace == some #[]

#guard caught
#guard uncaught

end Silmaril.Languages.Starlark.Frontend.Module.FrozenListIndexChecks

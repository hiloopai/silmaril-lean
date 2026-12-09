module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.HostFieldWriteChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def enabledProfile : Lowering.Resolve.Profile :=
  { fieldStore := true, print := true, host := [.makeObject .hasFields, .freeze] }
private def initial : Modules.Loader.Session := {runtime := {printTrace := some #[]}}

private def run (src : String) (profile : Lowering.Resolve.Profile := enabledProfile) := do
  let graph ← Loader.prepareUsing (parseUtf8WithFieldStores file) #[⟨src.toUTF8, []⟩] #[profile]
  pure (graph.load 0 initial)

private def sourceProbe : Bool := Id.run do
  let source := "o = hasfields()\nalias = o\ndef rhs():\n    print(\"rhs\")\n    return [len]\ndef receiver():\n    print(\"receiver\")\n    return o\ndef write():\n    receiver().x = rhs()\nwrite()\nresult = alias.x[0](\"abc\")\n"
  let .ok (.ok pub out) := run source | return false
  let some (.moduleObj address) := pub.exports.lookup "alias" | return false
  let .ok (.list list) := out.runtime.heap.objectAttr address "x" | return false
  return pub.exports.lookup "o" == some (.moduleObj address) &&
    pub.exports.lookup "result" == some (.scalar (.int 3)) &&
    out.runtime.heap[list]? == some ⟨.list [.builtin .len], true⟩ &&
    out.runtime.printTrace == some #["rhs".toUTF8.data, "receiver".toUTF8.data] && out.cache.map Prod.fst == [0]

private def faultProbe : Bool := Id.run do
  let source := "o = hasfields()\no.n_ode = 4\ndef rhs():\n    print(\"rhs\")\n    return 9\ndef receiver():\n    print(\"receiver\")\n    return _freeze(o)\nreceiver().node = rhs()\n"
  let .ok (.error (.initialization 0 (.runtime (.fieldStoreFrozen .hasFields))) reached) := run source |
    return false
  return reached.runtime.printTrace == some #["rhs".toUTF8.data, "receiver".toUTF8.data] &&
    reached.cache.isEmpty && reached.runtime.heap.toList.any (fun cell => cell ==
      ⟨.hostObject .hasFields [("n_ode", .scalar (.int 4))], true⟩)

private def boundaryProbe : Bool := Id.run do
  let source := "o = hasfields()\no.x = None\n"
  let .error (.intake 0 (.validation (.unsupportedFieldStore site))) :=
    run source {enabledProfile with fieldStore := false} | return false
  let table := (List.range 128).map (fun n => (s!"x{n}", Lists.Value.scalar .none))
  let .error (.fieldStoreMemberLimit 129) :=
    Builtins.HostObject.Store.check .hasFields false table "other" (.scalar .none) | return false
  let .ok replaced := Builtins.HostObject.Store.check .hasFields false table "x0" (.scalar (.int 12)) |
    return false
  return site.name == "x" && replaced.length == 128 &&
    Builtins.HostObject.Store.suggest "node" ["payload", "n_ode"] == some "n_ode"

#guard sourceProbe
#guard faultProbe
#guard boundaryProbe

end Silmaril.Languages.Starlark.Frontend.Module.HostFieldWriteChecks

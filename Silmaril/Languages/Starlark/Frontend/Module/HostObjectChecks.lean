module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.HostObjectChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def host : Lowering.Resolve.Profile := {host := [.makeObject .hasFields]}

/-- Only the producer can resolve the constructor. The consumer calls the
exported value. Aliases share identity on each route; allocating module
frames in a different order can change concrete addresses across routes. -/
private def loadedProbe : Bool := Id.run do
  let producer := "make = hasfields\nx = make()\n"
  let consumer := "load(\"src\", \"x\", \"make\")\nalias = x\nz = make(*[], **{})\nprint(type(x), str(x), repr(x), repr([x]), bool(x), x == alias, x == z)\n"
  let .ok graph := Loader.prepareConfigured file #[⟨⟨producer.toUTF8, []⟩, host⟩,
      ⟨⟨consumer.toUTF8, [("src", 0)]⟩, {print := true}⟩] | return false
  let initial : Modules.Loader.Session := {runtime := {printTrace := some #[]}}
  let .ok _ warm := graph.load 0 initial | return false
  let .ok coldExport cold := graph.load 1 initial | return false
  let .ok warmExport warmed := graph.load 1 warm | return false
  for (published, reached) in [(coldExport, cold), (warmExport, warmed)] do
    let some (.moduleObj address) := published.exports.lookup "alias" | return false
    let some (.moduleObj fresh) := published.exports.lookup "z" | return false
    let producerValue := reached.cache.lookup 0 >>= (·.exports.lookup "x")
    unless address != fresh && producerValue == some (.moduleObj address) &&
        reached.runtime.printTrace == some #["hasfields hasfields hasfields [hasfields] True True False".toUTF8.data] &&
        reached.runtime.heap[address]? == some ⟨.hostObject .hasFields [], true⟩ &&
        reached.runtime.heap[fresh]? == some ⟨.hostObject .hasFields [], true⟩ &&
        reached.cache.map Prod.fst == [1, 0] do return false
  return true

private def refusals : Bool := Id.run do
  if (Loader.prepareConfigured file #[⟨⟨"x = hasfields()\n".toUTF8, []⟩, {}⟩]).isOk then return false
  for (source, message) in [
      ("x = hasfields()\nx.blah\n", "hasfields has no .blah field or method"),
      ("hasfields(1)\n", "hasfields: unexpected arguments"),
      ("hasfields(k=1)\n", "hasfields: unexpected arguments")] do
    let .ok graph := Loader.prepareConfiguredWithBareTupleValues file #[⟨⟨source.toUTF8, []⟩, host⟩] |
      return false
    let .error (.initialization 0 (.runtime err)) reached := graph.load 0 | return false
    if Builtins.Catch.errorBytes? err != some message.toUTF8.data then return false
    if reached.runtime.heap.toList.any (fun cell => match cell.contents with
        | .hostObject .. => message != "hasfields has no .blah field or method"
        | _ => false) then return false
  return true

#guard loadedProbe
#guard refusals

end Silmaril.Languages.Starlark.Frontend.Module.HostObjectChecks

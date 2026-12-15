module

import Silmaril.Wasm.Component.ForthEngine.Engine.Thms
meta import Silmaril.Wasm.Component.ForthEngine.Engine.Init
meta import Silmaril.Wasm.Component.ForthEngine.Session.Link
meta import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Session.Exec

/-! # Registered multivalue words on a resident engine -/

namespace Silmaril.Wasm.ForthEngineComponent.Checks
open Execution.ForthEngine

private meta def ws := Providers.table
private meta def m := Module.engine .growing ws true (some 1)
private meta def dict : Component.Reference.DirectLift.Root.Args :=
  [("dict-0", .coreModule (Providers.module .unsigned))]

#guard (link? ws true m []).isNone
#guard (link? ws true m [("dict-0", .coreModule {})]).isNone

-- The Core runner in `executes_iff_run?` invokes the same stored instance.
-- Retry /mod at the same PC after registration, then inspect both results.
private meta def retry : Option (List Session.Reply) := do
  let core ← (Module.emit .growing ws true (some 1)).toOption
  let bytes ← (wrap ws true core).toOption
  let c ← (Component.Conformance.decodeRef bytes).toOption
  let root ← Component.Reference.DirectLift.Root.prepare? c dict
  guard (root.funcs.length == 11)
  let d ← link? ws true m dict
  let inputs : List (Input true) :=
    [⟨.call .append, by decide, [Op.builtin.tag, 2], rfl⟩,
     ⟨.call .append, by decide, [Op.halt.tag, 0], rfl⟩,
     ⟨.call .push, by decide, [20], rfl⟩, ⟨.call .push, by decide, [6], rfl⟩,
     ⟨.call .step, by decide, [], rfl⟩, ⟨.call .pc, by decide, [], rfl⟩,
     .register, .register, ⟨.call .drive, by decide, [], rfl⟩,
     ⟨.call .peek, by decide, [0], rfl⟩, ⟨.call .peek, by decide, [1], rfl⟩]
  let (_, replies) ← Session.run? SingleThreaded.neverFail 2000 d.inst d.store (inputs.map Input.request)
  return replies

private meta def status (x : Cell) : Session.Reply := .done (.values [.i32 x])

#guard retry = some ([0, 0, 0, 0, -8, 0, 0, 0, 1].map status ++
  [.done (.values [.i64 3]), .done (.values [.i64 2])])

end Silmaril.Wasm.ForthEngineComponent.Checks

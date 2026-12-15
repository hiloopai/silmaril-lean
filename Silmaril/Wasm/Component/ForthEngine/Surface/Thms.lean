module

public import Silmaril.Wasm.Component.ForthEngine.Surface.Defs
import Silmaril.Proofs.Wasm.Component.ForthEngine.Surface

/-! # Preparing the component from Core modules and named entry addresses -/

public section
namespace Silmaril.Wasm.ForthEngineComponent
open Component Component.Runtime Component.Reference.DirectLift
open Execution.ForthEngine
open Silmaril.Proofs.Wasm.Component.Reference (liftedFt)

variable {registered : Bool} {e : Method} {addr : Method → Nat}

theorem methodExports_lookup (h : e ∈ Method.all registered) :
    (methodExports registered).lookup e.name = some ⟨e.ordinal⟩ :=
  Proofs.methodExports_lookup h

theorem methodFuncs_get (h : e ∈ Method.all registered) :
    (methodFuncs registered addr)[e.ordinal]? =
      some (.lifted (addr e) (liftedFt e.export_) {} ⟨0⟩) :=
  Proofs.methodFuncs_get h

/-- A function found by the Core dispatcher has the same address
in the Component instance export map. -/
theorem lookup_func {mi : Execution.Core.ModuleInst} {name : String} {a : Nat}
    (h : Game.Accept.exportFunc? mi name = some a) :
    Instantiate.lookupExport? (Engine.Core3.instExports mi) name = some (.func a) :=
  Proofs.lookup_func h

/-- After preparing the imported dictionaries and the Core engine, all
generated Component functions lift the engine's actual named entries.
The lifts and exports leave the shared Core store untouched. -/
theorem prepare_surface {ws : Words.Table} {m : Wasm.Module} {args : Root.Args} {p : Root.State}
    {imports : List Execution.Core.ExternAddr}
    {shared : Execution.Core.Store (CanonHost Root.engine)} {mi : Execution.Core.ModuleInst}
    (hp : Root.prepare? (dictionaries ws) args = some p)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) p.shared m (wires ws) p.frame = some imports)
    (hm : Engine.Core3.prepareE? p.shared m imports = some (shared, mi, none))
    (ha : ∀ e ∈ Method.all registered, Game.Accept.exportFunc? mi e.name = some (addr e)) :
    ∃ s, Root.prepare? (component ws registered m) args = some s ∧
      s.shared = shared ∧ s.exports = methodExports registered ∧ s.funcs = methodFuncs registered addr :=
  Proofs.prepare_surface hp hw hm ha

end Silmaril.Wasm.ForthEngineComponent

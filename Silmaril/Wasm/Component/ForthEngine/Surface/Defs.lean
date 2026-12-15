module

public import Silmaril.Wasm.Component.ForthEngine.Binary.Defs
public import Silmaril.Wasm.Component.ForthEngine.Interface.Defs
public import Silmaril.Wasm.Component.Reference.DirectLift.Root.Thms
public import Silmaril.Wasm.Game.Accept.Export.Defs

/-! # Component export table and canonical lifts of one resident engine -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent
open Component.Runtime Component.Reference.DirectLift
open Silmaril.Proofs.Wasm.Component.Reference (liftedFt)

/-- The Component function ids are dense, independently of the number
of linked providers and the Core addresses they occupy. -/
def methodExports (registered : Bool) : List (String × FuncId) :=
  (Method.all registered).map fun e => (e.name, ⟨e.ordinal⟩)

/-- Each function lifts a named Core entry in the same owner with
default canonical options. -/
def methodFuncs (registered : Bool) (addr : Method → Nat) : List (CFuncInst Root.engine) :=
  (Method.all registered).map fun e => .lifted (addr e) (liftedFt e.export_) {} ⟨0⟩

end Silmaril.Wasm.ForthEngineComponent

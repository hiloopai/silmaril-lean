module

public import Silmaril.Wasm.Execution.Core.Store

/-! # A checked page maximum at the current Core memory instance -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

/-- The physical ceiling is independent of the three logical slot limits.
Even without a declared maximum, memory32 has at most 65536 pages. -/
structure PageLimit (mi : Core.MemInst) (cap : Option Nat) : Prop where
  addr : mi.type.address = .i32
  declared : mi.type.limits.max.map Fin.val = cap
  positive : 1 ≤ mi.pages
  bounded : mi.pages ≤ cap.getD 65536

end Silmaril.Wasm.Execution.ForthEngine.Module

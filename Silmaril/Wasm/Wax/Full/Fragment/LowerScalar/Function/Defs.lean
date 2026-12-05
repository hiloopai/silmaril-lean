module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Defs

@[expose] public section

/-! # Scalar functions: definitions

* `StmtOf Γ j e`: the full statement `j` is the embedding of the scalar expression `e`, with fuel
  for check position. A function body relates to its source expressions by
  `List.Forall₂ (StmtOf Γ) body es`.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- A statement of the scalar profile and its source expression. -/
def StmtOf (Γ : ScalarLocals) (j : Instr Loc) (e : Wax.Instr) : Prop :=
  ∃ l c k, j = embedInstr l e ∧ scalarCode Γ e = some (c, k) ∧ scalarDepth e + 1 < dispatchFuel

end Silmaril.Wasm.Wax.Full.Fragment

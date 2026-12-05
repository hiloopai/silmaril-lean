module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

@[expose] public section

/-! # Scalar statements in check position: definitions

`Elab.seqWith` elaborates the trailing statement of a block or function body with a single
result in check position (`Elab.elabCheckedAt`). There it is first offered to the lanes'
check modes (`Config.checked`); if they decline, it is synthesized and checked with
`checkWith`.

* `CheckedScalarStmt Γ j`: `j` is a scalar statement with fuel for check position.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- A scalar statement, with fuel for check position. -/
def CheckedScalarStmt (Γ : ScalarLocals) (j : Instr Loc) : Prop :=
  ∃ l e c k, j = embedInstr l e ∧ scalarCode Γ e = some (c, k) ∧ scalarDepth e + 1 < dispatchFuel

end Silmaril.Wasm.Wax.Full.Fragment

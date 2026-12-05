module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

@[expose] public section

/-! # Scalar statements in check position: definitions

`Elab.seqWith` elaborates the trailing statement of a block or function body with a single
result in check position (`Elab.elabCheckedAt`). There it is first offered to the lanes'
check modes (`Config.checked`); if they decline, it is synthesized and checked with
`checkWith`.

* `GCCheckDeclines t i`: the gc lane's check mode declines `i` against `t`. The gc lane's
  `GC.construct?` is a `partial def`, so this cannot be computed in a proof; it is a
  hypothesis. By inspection `construct?` claims only allocations (`struct`, `array`, `string`
  forms) and is `none` on scalar expressions.
* `CheckedScalarStmt Γ j`: `j` is a scalar statement with fuel for check position, which the
  gc check mode declines at every type.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- The gc lane's check mode declines `i` against `t`. -/
def GCCheckDeclines (t : IValType) (i : Instr Loc) : Prop :=
  ∀ G recur, GC.construct? G recur (some t) i = none

/-- A scalar statement that the production check lanes decline, with fuel for check position. -/
def CheckedScalarStmt (Γ : ScalarLocals) (j : Instr Loc) : Prop :=
  ∃ l e c k, j = embedInstr l e ∧ scalarCode Γ e = some (c, k) ∧ scalarDepth e + 1 < dispatchFuel ∧
    ∀ t, GCCheckDeclines t j

end Silmaril.Wasm.Wax.Full.Fragment

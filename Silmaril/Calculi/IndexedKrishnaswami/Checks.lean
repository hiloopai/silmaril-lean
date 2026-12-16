module

import Silmaril.Calculi.IndexedKrishnaswami.Thms

/-! # Empty packets and a heterogeneous permutation -/

namespace SSA.Indexed.MLIR

open Silmaril.MLIR.Institution (Model)

variable {S : Vocabulary} {m n : Nat} (Γ : Fin n → S.Ty) (f : Fin m → Fin n)

private def wires : Silmaril.MLIR.Institution.Block S Γ (Γ ∘ f) := fun i => .var (f i)

example (M : Model S) (env : Silmaril.MLIR.Institution.Assignment M.carrier Γ) :
    Silmaril.MLIRSSA.exits M Γ
      (Silmaril.Calculi.SSABridge.toRegion (emit mixed (wires Γ f)).expand)
      env 0 (Silmaril.MLIRSSA.encode M (Γ := Γ ∘ f) (fun i => env (f i))) :=
  (exits_iff mixed M _ _ _ _).mpr ⟨rfl, rfl⟩

example : (emit allIndexed (wires Γ (Fin.elim0 : Fin 0 → Fin n))).expand = .unit := rfl

example : (emit mixed (wires Γ f)).expand = (emit allIndexed (wires Γ f)).expand :=
  (emit_expand mixed _).trans (emit_expand allIndexed _).symm

end SSA.Indexed.MLIR

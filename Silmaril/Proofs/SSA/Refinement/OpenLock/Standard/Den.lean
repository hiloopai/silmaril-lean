module

public import Silmaril.SSA.Refinement.OpenLock.Standard.Defs

/-! Denotations of the actual standard regions and a witness to N1's precondition. -/

public section

namespace SSA.Refinement.OpenLock.Standard.Proofs

open Nom SepAlg Pool Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {ℓ m t : A}

theorem forward_den (ℓ m : A) :
    forward.den (locks ℓ m) = pair ℓ m (Tree.ret PUnit.unit) := by
  rw [forward, CTm9BA.den_acquire, CTm9BA.den_acquire]
  rw [ModelD16.val_lg, ModelD16.val_lg]
  rw [SSA.Std.val_var_sD16, SSA.Std.val_var_zD16, SSA.Std.val_var_zD16]
  rfl

theorem backward_den (ℓ m : A) :
    backward.den (locks ℓ m) = pair m ℓ (Tree.ret PUnit.unit) := by
  rw [backward, CTm9BA.den_acquire, CTm9BA.den_acquire]
  rw [ModelD16.val_lg, ModelD16.val_lg]
  rw [SSA.Std.val_var_sD16, SSA.Std.val_var_zD16, SSA.Std.val_var_zD16]
  rfl

theorem n1L_den (γ : Inputs A) :
    n1L.den γ = acquireN γ.2 (releaseN γ.2 (Tree.ret PUnit.unit)) := by
  rw [n1L, CTm9BA.den_acquire, CTm9BA.den_release]
  rw [ModelD16.val_lg, SSA.Std.val_var_zD16]
  rfl

theorem n1R_den (γ : Inputs A) : n1R.den γ = Tree.ret PUnit.unit := rfl

omit [Infinite A] in
private theorem single_cell (ℓ : A) (φ : Fml A) :
    shares (Heap A) {ℓ} ∅ φ = cell (Heap A) ℓ (half false φ) := by
  unfold shares cell
  congr 3
  apply FMap.ext_val
  funext k
  rw [FMap.val_single]; simp [onKeys]

theorem resource_sat (γ : Inputs A) : resource γ ∈ n1Pre.sat γ := by
  have eq : (resource γ).1 =
      cellAtD16 (1 / 2) half_pos' half_le_one false (.var .z) lockRD16.wk γ := by
    rw [cellAtD16, SSA.Std.val_var_zD16]
    exact single_cell (A := A) γ.2 (invariant γ)
  rw [n1Pre, halfF_assnD16]
  refine ⟨(emp, (resource γ).2), ((resource γ).1, Obs.none), ⟨rfl, rfl⟩, ?_,
    prod_join_iff.mpr ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩
  exact ⟨eq, rfl, thr_preciseD16 _⟩

end

end SSA.Refinement.OpenLock.Standard.Proofs

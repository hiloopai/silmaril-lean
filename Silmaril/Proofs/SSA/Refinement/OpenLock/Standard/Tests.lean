module

public import Silmaril.SSA.Refinement.OpenLock.Standard.Defs
import Silmaril.Proofs.SSA.Refinement.OpenLock.Standard.Den

/-! Specialize both endpoint tests and both order comparisons to the standard programs. -/

public section

namespace SSA.Refinement.OpenLock.Standard.Proofs

open Nom SepAlg Pool Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {ℓ m t : A}

open Observations

private theorem unit_support : supp (𝔸 := A) PUnit.unit ⊆ D :=
  supp_subset (fun _ _ => rfl)

theorem two_locks (ne : ℓ ≠ m) :
    let γ := locks ℓ m
    let E := rival (Heap A) PUnit ℓ m (emptyInv A)
    let σ := startCfg (Heap A) {ℓ, m} {m} (emptyInv A) t
    StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (forward.den γ)) ⟨false⟩ ⟨false⟩ ∧
    ¬ StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (backward.den γ)) ⟨false⟩ ⟨false⟩ ∧
    StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (backward.den γ)) ⟨false⟩ ⟨true⟩ := by
  dsimp only
  rw [forward_den, backward_den]
  exact pair_test (thr_preciseD16 _) rfl ne

theorem two_orders (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D) :
    let γ := locks ℓ m
    let p := shares (Heap A) {ℓ, m} ∅ (emptyInv A)
    let a := forward.den γ
    let b := backward.den γ
    EquivSRev (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D a b p ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D a b p ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D b a p := by
  dsimp only
  rw [forward_den, backward_den]
  exact ⟨pair_old hl hm unit_support ne, pair_incomparable (thr_preciseD16 _) rfl ne⟩

theorem n1_test (γ : Inputs A) :
    let R := invariant γ
    let E := holder (Heap A) PUnit γ.2 R
    let σ := startCfg (Heap A) {γ.2} {γ.2} R t
    StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (n1L.den γ)) .unit .unit ∧
    Ends (modelD16 A).Mt (thrD16 A).sem E D (σ (n1R.den γ)) .unit
      (Cfg.oneRet (table (Heap A) {γ.2} {γ.2} R) t .unit (resource γ).1 none) .unit ∧
    ¬ StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (n1R.den γ)) .unit .unit := by
  dsimp only
  rw [n1L_den, n1R_den]
  exact single_test (thr_preciseD16 _) PUnit.unit

theorem n1_orders (γ : Inputs A) (hl : γ.2 ∈ D) :
    LeSRev (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) (resource γ).1 ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅)
      D (n1L.den γ) (n1R.den γ) (resource γ).1 := by
  rw [n1L_den, n1R_den]
  exact ⟨single_old (thr_preciseD16 _) hl unit_support, single_not_le (thr_preciseD16 _) _⟩

end

end SSA.Refinement.OpenLock.Standard.Proofs

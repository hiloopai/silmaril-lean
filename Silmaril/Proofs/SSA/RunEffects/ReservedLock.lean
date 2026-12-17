module

public import Silmaril.SSA.RunEffects.EffectRules.Thms
public import Silmaril.SSA.RunEffects.Heap.Thms

public noncomputable section

namespace SSA.RunEffects.Reserved.Example

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open RunEffects.Example Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (x : ℚ) (hx : 0 < x) (hu : x ≤ 1)

/-- The stationary observer works even after the witness has chosen its names. -/
theorem Proofs.no_tag (lt : x < 1) {δ : Fx} {π : Pred} (tag : δ.has π) :
    ¬ Reserved.CEffReg (after (A := A) x hx hu) takeLock (before x hx hu) δ := by
  intro eff
  obtain ⟨ℓ⟩ : Nonempty A := inferInstance
  let γ : (model A).env context := ((PUnit.unit, ℓ), ℓ)
  have h := (eff π tag γ _ (before_mem x hx hu γ)
    _ Finset.subset_union_left Finset.subset_union_right).2
  unfold takeLock at h
  rw [CTm.den_acquire] at h
  cases π with
  | ro => exact not_holds_share hx lt mt_not_blocked (thr_precise _) .ro h
  | det =>
    obtain ⟨_, b⟩ := h
    exact not_holds_share hx lt mt_not_blocked (thr_precise _) .det b
  | nb => exact not_nb_share hx lt (thr_precise _) (NbR.iff_nb.mp h)

end SSA.RunEffects.Reserved.Example

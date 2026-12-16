module

public import Silmaril.SSA.LocalPoolUniformity.Ledger.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Thms

/-! Heredity and equivariance of the prefix test. -/

public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

theorem regFull {i : ℕ} {x y : Reg} (h : OJoin (some ⟨i⟩) x y) :
    x = none ∧ y = some ⟨i⟩ := by
  cases x with
  | none => exact ⟨rfl, h⟩
  | some _ => obtain ⟨_, h, _⟩ := OJoin.some_some_iff.1 h; exact h.elim

theorem admissibleDown {a b w : Store} (h : Join a b w) (hw : Admissible w) : Admissible a := by
  intro j hj
  obtain ⟨he, hc⟩ := hw j (regFull (hj ▸ h.2.2)).2
  exact ⟨fun i hi => he i (regFull (hi ▸ h.2.1)).2,
    fun _ _ _ _ _ lt hx hy => hc _ _ _ _ _ lt (extendsMap h.1 hx) (extendsMap h.1 hy)⟩

theorem admissibleSmul (π : FinPerm ℤ) {w : Store} (hw : Admissible w) : Admissible (π • w) := by
  intro j hj
  obtain ⟨he, hc⟩ := hw j hj
  refine ⟨he, fun a b i x y lt hx hy => ?_⟩
  have h := hc (π⁻¹ a) (π⁻¹ b) i (π⁻¹ • x) (π⁻¹ • y) lt
    (FMap.val_of_smul_val hx) (FMap.val_of_smul_val hy)
  cases x <;> cases y
  · exact h
  · exact h
  · exact h
  · exact π⁻¹.injective h

end SSA.LocalPoolUniformity.Proofs

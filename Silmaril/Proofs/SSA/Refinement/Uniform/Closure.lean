module

public import Silmaril.SSA.Refinement.Uniform.Clock.Defs

/-!
# Parts and renamings of a checked history

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

theorem down {h g w : State} (hj : Join h g w) (hw : Checked w) : Checked h := by
  have hwc := hw.1
  have h₁ : (h.2.1.n = 0 ∨ g.2.1.n = 0) ∧ h.2.1.n + g.2.1.n = w.2.1.n := hj.2.1
  have h₂ : (h.2.2.n = 0 ∨ g.2.2.n = 0) ∧ h.2.2.n + g.2.2.n = w.2.2.n := hj.2.2
  exact ⟨by omega, fun a b i x y hm hx hy =>
    hw.2 a b i x y (by omega) (extendsMap hj.1 hx) (extendsMap hj.1 hy)⟩

theorem rename (π : FinPerm ℤ) {w : State} (hw : Checked w) : Checked (π • w) := by
  refine ⟨hw.1, ?_⟩
  intro a b i x y hm hx hy
  have h := hw.2 (π⁻¹ a) (π⁻¹ b) i (π⁻¹ • x) (π⁻¹ • y) hm
    (FMap.val_of_smul_val hx) (FMap.val_of_smul_val hy)
  cases x <;> cases y
  · exact h
  · exact h
  · exact h
  · exact π⁻¹.injective h

end Proofs

end SSA.Refinement.Uniform

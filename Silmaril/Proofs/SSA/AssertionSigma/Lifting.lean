module

public import Silmaril.SSA.AssertionSigma.Lifting.Defs

/-! Classification by open partial elements. -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) {A B E : PSh C}

theorem decode_classify (p : D.Map A B) : D.decode (D.classify p) = p := by
  ext i x y
  change y ∈ ((D.ofHom (yonedaEquiv.symm x)).comp p).val i (𝟙 i) ↔ _
  rw [ofHom_comp_val]
  simp

theorem classify_decode (g : A ⟶ D.liftObj B) : D.classify (D.decode g) = g := by
  ext i x : 5
  change (D.ofHom (yonedaEquiv.symm x)).comp (D.decode g) = D.element g x
  ext j f y
  rw [ofHom_comp_val]
  change y ∈ (D.element g (A.map f.op x)).val j (𝟙 j) ↔ _
  rw [element_at_id]

theorem classify_comp (f : A ⟶ B) (q : D.Map B E) :
    D.classify ((D.ofHom f).comp q) = f ≫ D.classify q := by
  ext i x : 5
  change (D.ofHom (yonedaEquiv.symm x)).comp ((D.ofHom f).comp q) =
    (D.ofHom (yonedaEquiv.symm (f.app i x))).comp q
  rw [← comp_assoc, ← ofHom_comp, yonedaEquiv_symm_naturality_right]

theorem ofTruth_truth {i : C} (p : D.Map (yoneda.obj i) (one C)) :
    D.ofTruth (D.truth p) = p := by
  ext j f y
  change (D.truth p).val f ↔ y ∈ p.val j f
  rw [truth_apply]
  exact ⟨fun ⟨z, h⟩ => (PUnit.ext z y) ▸ h, fun h => ⟨y, h⟩⟩

theorem truth_restrict {i j : C} (f : j ⟶ i) (p : D.Map (yoneda.obj i) (one C)) :
    (D.truth ((D.ofHom (yoneda.map f)).comp p)).val = (D.truth p).val.pullback f := by
  ext k g
  rw [Sieve.pullback_apply, truth_apply, truth_apply, ofHom_comp_val]
  rfl

end Silmaril.SSA.AssertionSigma.Dominance.Proofs

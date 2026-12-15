module

public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.Distributive

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Distributive.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- Uniqueness of copairing, with no context. -/
theorem desc_ext {A B C : V} {h h' : A ⊕ₒ B ⟶ C} (hl : inl A B ≫ h = inl A B ≫ h')
    (hr : inr A B ≫ h = inr A B ≫ h') : h = h' :=
  proof_desc_ext hl hr

/-- Copairing is natural in the target. -/
theorem desc_comp {A B C D : V} (f : A ⟶ C) (g : B ⟶ C) (k : C ⟶ D) :
    desc f g ≫ k = desc (f ≫ k) (g ≫ k) :=
  desc_ext (by simp) (by simp)

/-- `lift_inl_case` for a composite. -/
theorem lift_comp_inl_case {Γ Γ' A B C D : V} (u : Γ ⟶ Γ') (v : Γ ⟶ C) (w : C ⟶ A)
    (f : Γ' ⊗ A ⟶ D) (g : Γ' ⊗ B ⟶ D) :
    lift u (v ≫ w ≫ inl A B) ≫ case f g = lift u (v ≫ w) ≫ f := by
  rw [← Category.assoc, lift_inl_case]

/-- `lift_inr_case` for a composite. -/
theorem lift_comp_inr_case {Γ Γ' A B C D : V} (u : Γ ⟶ Γ') (v : Γ ⟶ C) (w : C ⟶ B)
    (f : Γ' ⊗ A ⟶ D) (g : Γ' ⊗ B ⟶ D) :
    lift u (v ≫ w ≫ inr A B) ≫ case f g = lift u (v ≫ w) ≫ g := by
  rw [← Category.assoc, lift_inr_case]

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_distl (Δ A B : V) : Δ ◁ inl A B ≫ distl Δ A B = inl (Δ ⊗ A) (Δ ⊗ B) :=
  inl_case _ _

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_distl (Δ A B : V) : Δ ◁ inr A B ≫ distl Δ A B = inr (Δ ⊗ A) (Δ ⊗ B) :=
  inr_case _ _

/-- The distributivity map is an isomorphism; its inverse is the copairing of `Δ ◁ inl` and
`Δ ◁ inr`. -/
def distlIso (Δ A B : V) : Δ ⊗ (A ⊕ₒ B) ≅ (Δ ⊗ A) ⊕ₒ (Δ ⊗ B) where
  hom := distl Δ A B
  inv := desc (Δ ◁ inl A B) (Δ ◁ inr A B)
  hom_inv_id := case_ext (by simp) (by simp)
  inv_hom_id := desc_ext (by simp) (by simp)

end Distributive

end SSA

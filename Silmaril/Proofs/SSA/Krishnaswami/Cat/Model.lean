module

public import Silmaril.SSA.Krishnaswami.Cat.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Model

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Copow

variable {M : Model V} {P : M.Obj} {A : V} {X : M.Obj} (c : Copow M P A X)

theorem proof_reidx_cocur {Γ' Γ : V} {Q : M.Obj} (u : Γ' ⟶ Γ) (g : Γ ⊗ A ⟶ M.hom P Q) :
    u ≫ c.cocur g = c.cocur (u ▷ A ≫ g) := by
  apply c.ext
  rw [c.inn_cocur, ← Category.assoc, c.comp_inn_cocur]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M P A₁ X₁) (c₂ : Copow M P A₂ X₂)
  {Γ : V} {Q : M.Obj}

theorem proof_sum_inn_cocur (g : Γ ⊗ (A₁ ⊕ₒ A₂) ⟶ M.hom P Q) :
    M.comp (snd Γ (A₁ ⊕ₒ A₂) ≫ Distributive.desc
        (M.comp c₁.inn (toUnit _ ≫ M.cinl X₁ X₂))
        (M.comp c₂.inn (toUnit _ ≫ M.cinr X₁ X₂)))
      (fst Γ (A₁ ⊕ₒ A₂) ≫ M.copair (c₁.cocur (Γ ◁ Distributive.inl A₁ A₂ ≫ g))
        (c₂.cocur (Γ ◁ Distributive.inr A₁ A₂ ≫ g))) = g := by
  apply Distributive.case_ext
  · have h := congrArg (fun k => fst Γ A₁ ≫ k) (M.inl_copair
      (c₁.cocur (Γ ◁ Distributive.inl A₁ A₂ ≫ g)) (c₂.cocur (Γ ◁ Distributive.inr A₁ A₂ ≫ g)))
    simp only [M.reidx_comp, comp_toUnit_assoc] at h
    simp only [M.reidx_comp, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
      Distributive.inl_desc, M.assoc, comp_toUnit_assoc, h, c₁.inn_cocur]
  · have h := congrArg (fun k => fst Γ A₂ ≫ k) (M.inr_copair
      (c₁.cocur (Γ ◁ Distributive.inl A₁ A₂ ≫ g)) (c₂.cocur (Γ ◁ Distributive.inr A₁ A₂ ≫ g)))
    simp only [M.reidx_comp, comp_toUnit_assoc] at h
    simp only [M.reidx_comp, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
      Distributive.inr_desc, M.assoc, comp_toUnit_assoc, h, c₂.inn_cocur]

theorem proof_sum_ext {g g' : Γ ⟶ M.hom (M.coprod X₁ X₂) Q}
    (h : M.comp (snd Γ (A₁ ⊕ₒ A₂) ≫ Distributive.desc
          (M.comp c₁.inn (toUnit _ ≫ M.cinl X₁ X₂))
          (M.comp c₂.inn (toUnit _ ≫ M.cinr X₁ X₂))) (fst Γ (A₁ ⊕ₒ A₂) ≫ g)
       = M.comp (snd Γ (A₁ ⊕ₒ A₂) ≫ Distributive.desc
          (M.comp c₁.inn (toUnit _ ≫ M.cinl X₁ X₂))
          (M.comp c₂.inn (toUnit _ ≫ M.cinr X₁ X₂))) (fst Γ (A₁ ⊕ₒ A₂) ≫ g')) :
    g = g' := by
  apply M.copair_ext
  · apply c₁.ext
    have h' := congrArg (fun k => Γ ◁ Distributive.inl A₁ A₂ ≫ k) h
    simp only [M.reidx_comp, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
      Distributive.inl_desc, M.assoc, comp_toUnit_assoc] at h'
    simpa only [M.reidx_comp, comp_toUnit_assoc] using h'
  · apply c₂.ext
    have h' := congrArg (fun k => Γ ◁ Distributive.inr A₁ A₂ ≫ k) h
    simp only [M.reidx_comp, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
      Distributive.inr_desc, M.assoc, comp_toUnit_assoc] at h'
    simpa only [M.reidx_comp, comp_toUnit_assoc] using h'

end Copow

end Model

end SSA

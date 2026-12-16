module

public import Silmaril.SSA.StrongIndexed.Adjunction

public section

namespace Silmaril.SSA.StrongIndexed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V) {A B C Δ Δ' : V}

theorem comp_eq (f : M.Kd.Hom A B) (g : M.Kd.Hom B C) :
    M.Kd.comp f g = f ≫ (monad M).map g ≫ (monad M).μ.app C := by
  change M.comp f (M.cocur (snd A B ≫ g)) =
    f ≫ (U M).map ((F M).map g) ≫ (U M).map ((adjunction M).counit.app (freeObj M C))
  erw [← (U M).map_comp, ← (adjunction M).homEquiv_counit, homEquiv_eq]
  change _ = f ≫ post M ((transpose M B (freeObj M C)).symm g)
  rw [comp_post]
  change _ = M.comp f (toUnit A ≫ M.cocur (snd (𝟙_ V) B ≫ g))
  rw [M.reidx_cocur, whiskerRight_snd_assoc]

theorem pure_eq (f : A ⟶ B) : M.Kd.pure f = f ≫ (monad M).η.app B := by
  rw [unit_eq]
  rfl

theorem before (u : A ⟶ B) (g : M.Kd.Hom B C) : M.Kd.comp (M.Kd.pure u) g = u ≫ g :=
  M.Kd.pure_comp u g

theorem after (f : M.Kd.Hom A B) (v : B ⟶ C) :
    M.Kd.comp f (M.Kd.pure v) = f ≫ (monad M).map v := by
  erw [comp_eq, pure_eq, Functor.map_comp, Category.assoc, (monad M).right_unit, Category.comp_id]

theorem act_eq (Δ : V) (f : M.Kd.Hom A B) :
    M.Kd.act Δ f = Δ ◁ f ≫ strength M Δ B := by
  have h := M.Kd.act_comp Δ (M.Kd.pure f) (𝟙 ((monad M).obj B) : M.Kd.Hom _ B)
  erw [before, Category.comp_id, M.Kd.act_pure, before] at h
  exact h

private theorem natural_left (u : Δ ⟶ Δ') (A : V) :
    u ▷ (monad M).obj A ≫ strength M Δ' A = strength M Δ A ≫ (monad M).map (u ▷ A) := by
  have h := M.Kd.act_natural u (𝟙 ((monad M).obj A) : M.Kd.Hom _ A)
  rw [before, after] at h
  exact h

private theorem natural_right (Δ : V) (f : A ⟶ B) :
    Δ ◁ (monad M).map f ≫ strength M Δ B = strength M Δ A ≫ (monad M).map (Δ ◁ f) := by
  have h := M.Kd.act_comp Δ (𝟙 ((monad M).obj A) : M.Kd.Hom _ A) (M.Kd.pure f)
  erw [after, Category.id_comp, M.Kd.act_pure, after, act_eq] at h
  exact h

theorem natural (u : Δ ⟶ Δ') (f : A ⟶ B) :
    (u ⊗ₘ (monad M).map f) ≫ strength M Δ' B = strength M Δ A ≫ (monad M).map (u ⊗ₘ f) := by
  rw [tensorHom_def, Category.assoc, natural_right, ← Category.assoc, natural_left,
    Category.assoc, ← Functor.map_comp, ← tensorHom_def]

theorem unitor (A : V) :
    strength M (𝟙_ V) A ≫ (monad M).map (λ_ A).hom = (λ_ ((monad M).obj A)).hom := by
  have h := M.Kd.act_unit (𝟙 ((monad M).obj A) : M.Kd.Hom _ A)
  erw [after, before, Category.comp_id] at h
  exact h

theorem associator (Δ Δ' A : V) :
    strength M (Δ ⊗ Δ') A ≫ (monad M).map (α_ Δ Δ' A).hom =
      (α_ Δ Δ' ((monad M).obj A)).hom ≫ Δ ◁ strength M Δ' A ≫ strength M Δ (Δ' ⊗ A) := by
  have h := M.Kd.act_assoc Δ Δ' (𝟙 ((monad M).obj A) : M.Kd.Hom _ A)
  rw [after, before, act_eq M Δ] at h
  exact h

theorem eta (Δ A : V) :
    Δ ◁ (monad M).η.app A ≫ strength M Δ A = (monad M).η.app (Δ ⊗ A) := by
  have h := M.Kd.act_pure Δ (𝟙 A)
  erw [act_eq, whiskerLeft_id, pure_eq, pure_eq, Category.id_comp, Category.id_comp] at h
  exact h

theorem mu (Δ A : V) :
    Δ ◁ (monad M).μ.app A ≫ strength M Δ A =
      strength M Δ ((monad M).obj A) ≫ (monad M).map (strength M Δ A) ≫
        (monad M).μ.app (Δ ⊗ A) := by
  have h := M.Kd.act_comp Δ
    (𝟙 ((monad M).obj ((monad M).obj A)) : M.Kd.Hom _ ((monad M).obj A))
    (𝟙 ((monad M).obj A) : M.Kd.Hom _ A)
  erw [act_eq, comp_eq, comp_eq, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

end Silmaril.SSA.StrongIndexed.Proofs

module

public import Silmaril.SSA.StrongIndexed.Realization.Defs

public section

namespace Silmaril.SSA.StrongIndexed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V) {P Q : Computation M} {Γ A : V}

private theorem extend_eq (g : A ⟶ M.hom M.I Q) :
    (monad M).map g ≫ (U M).map ((adjunction M).counit.app Q) =
      post M ((transpose M A Q).symm g) := by
  change (U M).map ((F M).map g) ≫ _ = _
  erw [← (U M).map_comp, ← (adjunction M).homEquiv_counit, homEquiv_eq]
  rfl

private theorem inn_post (g : A ⟶ M.hom M.I Q) :
    M.inn A M.I ≫ post M ((transpose M A Q).symm g) = g :=
  (comp_post M _ _).trans ((transpose M A Q).apply_symm_apply g)

-- The parameterized extension into an arbitrary computation object.
private theorem extend_param (g : Γ ⊗ A ⟶ M.hom M.I Q) :
    strength M Γ A ≫ (monad M).map g ≫ (U M).map ((adjunction M).counit.app Q) =
      M.comp (snd Γ ((monad M).obj A)) (fst Γ ((monad M).obj A) ≫ M.cocur g) := by
  erw [extend_eq, comp_post]
  let X := (monad M).obj A
  change M.comp (M.comp (snd Γ X ≫ 𝟙 X)
    (M.cocur (fst Γ X ▷ A ≫ M.inn (Γ ⊗ A) M.I))) _ = _
  erw [Category.comp_id, M.assoc, M.cocur_comp, comp_toUnit_assoc, ← comp_post,
    Category.assoc, inn_post, M.reidx_cocur]

theorem canonical_linear (w : Γ ⟶ M.hom P Q) :
    Γ ◁ (U M).map ((adjunction M).counit.app P) ≫ evaluate M w =
      strength M Γ _ ≫ (monad M).map (evaluate M w) ≫
        (U M).map ((adjunction M).counit.app Q) := by
  have ep : toUnit Γ ≫ (adjunction M).counit.app P = M.cocur (snd Γ (M.hom M.I P)) := by
    change toUnit Γ ≫ M.cocur (snd _ _ ≫ 𝟙 _) = _
    erw [Category.comp_id, M.reidx_cocur, whiskerRight_snd]
    rfl
  erw [extend_param, evaluate, ← M.cocur_comp, ← ep, M.reidx_comp,
    whiskerLeft_snd, whiskerLeft_fst_assoc, M.reidx_comp (fst Γ _), comp_toUnit_assoc, ← M.assoc]
  change M.comp (_ ≫ post M _) _ = _
  erw [comp_post]
  rfl

theorem canonical_full (f : (monad M).free.obj A ⟶ (Monad.comparison (adjunction M)).obj Q) :
    ∃ g : freeObj M A ⟶ Q, post M g = f.f := by
  refine ⟨(transpose M A Q).symm ((monad M).η.app A ≫ f.f), ?_⟩
  have h : (monad M).map f.f ≫ (U M).map ((adjunction M).counit.app Q) =
      (monad M).μ.app A ≫ f.f := f.h
  erw [← extend_eq, Functor.map_comp, Category.assoc, h, ← Category.assoc,
    (monad M).right_unit, Category.id_comp]

end Silmaril.SSA.StrongIndexed.Proofs

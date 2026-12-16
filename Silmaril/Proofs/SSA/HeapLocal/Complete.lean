module

public import Silmaril.SSA.HeapLocal.Complete.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open HeapSlice CategoryTheory Calco2019
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : KleisliObj A true}

private theorem arrow_inl :
    arrow ((kSums A).inl (X := X) (Y := Y)) = ret true (injL X.of Y.of) := rfl

private theorem arrow_inr :
    arrow ((kSums A).inr (X := X) (Y := Y)) = ret true (injR X.of Y.of) := rfl

private theorem arrow_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    arrow ((kSums A).desc f g) = copair (arrow f) (arrow g) := by
  have l := congrArg arrow ((kSums A).inl_desc f g)
  have r := congrArg arrow ((kSums A).inr_desc f g)
  erw [arrow_comp, arrow_inl, ret_kc] at l
  erw [arrow_comp, arrow_inr, ret_kc] at r
  exact (copair_unique _).symm.trans (congrArg₂ copair l r)

theorem dagger_fix (f : X ⟶ (kSums A).sum Y X) :
    f ≫ (kSums A).desc (𝟙 Y) (dagger f) = dagger f := by
  suffices arrow (f ≫ (kSums A).desc (𝟙 Y) (dagger f)) = arrow (dagger f) from Kleisli.hom_ext this
  rw [arrow_comp, arrow_desc, arrow_id, arrow_dagger]
  exact (iter_fix _).symm

theorem dagger_natural (f : X ⟶ (kSums A).sum Y X) (g : Y ⟶ Z) :
    dagger (f ≫ (kSums A).map g (𝟙 X)) = dagger f ≫ g := by
  suffices arrow (dagger (f ≫ (kSums A).map g (𝟙 X))) = arrow (dagger f ≫ g) from Kleisli.hom_ext this
  unfold Coproducts.map
  rw [Category.id_comp]
  erw [arrow_dagger, arrow_comp, arrow_desc, arrow_comp, arrow_inl, arrow_inr, arrow_comp, arrow_dagger]
  exact (iter_natural (arrow f) (arrow g)).symm

theorem dagger_codiagonal (f : X ⟶ (kSums A).sum ((kSums A).sum Y X) X) :
    dagger (f ≫ (kSums A).merge) = dagger (dagger f) := by
  suffices arrow (dagger (f ≫ (kSums A).merge)) = arrow (dagger (dagger f)) from Kleisli.hom_ext this
  erw [arrow_dagger, arrow_comp, Coproducts.merge, arrow_desc, arrow_id, arrow_inr]
  have h := (iter_codiagonal (arrow f)).symm
  rw [ret, foldLoop, copair_comp] at h
  exact h

theorem dagger_uniform {U V : Obj A} (f : Kleisli.mk (monad A true) U ⟶ (kSums A).sum Y (.mk _ U))
    (g : Kleisli.mk (monad A true) V ⟶ (kSums A).sum Y (.mk _ V)) (u : V ⟶ U)
    (h : (Kleisli.Adjunction.toKleisli (monad A true)).map u ≫ f =
      g ≫ (kSums A).map (𝟙 Y) ((Kleisli.Adjunction.toKleisli (monad A true)).map u)) :
    (Kleisli.Adjunction.toKleisli (monad A true)).map u ≫ dagger f = dagger g := by
  have he := congrArg arrow h
  simp only [arrow_comp, Coproducts.map, Category.id_comp, arrow_desc, arrow_inl, arrow_inr,
    arrow_pure, ret_kc] at he
  erw [ret_kc] at he
  have hv : kc (arrow g) (ret true (changeLoop Y.of u)) = (show Hom V U from u).comp (arrow f) := by
    erw [ret, changeLoop, copair_comp]
    exact he.symm
  suffices arrow ((Kleisli.Adjunction.toKleisli (monad A true)).map u ≫ dagger f) = arrow (dagger g)
    from Kleisli.hom_ext this
  rw [arrow_comp, arrow_pure, ret_kc, arrow_dagger, arrow_dagger]
  exact (iter_uniform _ _ _ hv).symm

end Silmaril.SSA.HeapLocal.Proofs

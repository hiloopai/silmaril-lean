module

public import Silmaril.SSA.HeapLocal.Kleisli.Defs

/-! # Symmetric monoidal Kleisli categories, heap note §4.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.KleisliTensor

open HeapSlice CategoryTheory MonoidalCategory
variable (A : Type) [DecidableEq A] [Infinite A] (b : Bool)

/-- The tensor on arrows applies parallel composition to the two local results. -/
@[instance_reducible] noncomputable def monoidal : MonoidalCategory (KleisliObj A b) where
  tensorObj := obj
  tensorHom := both
  whiskerLeft X {_ _} f := left X f
  whiskerRight := right
  tensorUnit := (J A b).obj (𝟙_ (Obj A))
  associator := assoc
  leftUnitor X := (J A b).mapIso (λ_ X.of)
  rightUnitor X := (J A b).mapIso (ρ_ X.of)
  tensorHom_def f g := by
    apply arrow_ext; rw [arrow_comp]
    exact ktensor_right_left (arrow f) (arrow g)
  whiskerLeft_id X Y := arrow_ext (ctx_unit X.of Y.of)
  id_whiskerRight X Y := arrow_ext (rctx_unit X.of Y.of)
  id_tensorHom_id X Y := by
    apply arrow_ext
    rw [arrow_both, arrow_id, arrow_id, ktensor_right_left, rctx_unit, ctx_unit, unit_kc]; rfl
  tensorHom_comp_tensorHom f g h k := by
    apply arrow_ext
    simp only [arrow_comp, arrow_both]
    exact ktensor_comp (arrow f) (arrow g) (arrow h) (arrow k)
  associator_naturality f g h := by
    apply arrow_ext; rw [arrow_comp, arrow_comp]
    exact ktensor_assoc (arrow f) (arrow g) (arrow h)
  leftUnitor_naturality f := by
    apply arrow_ext; rw [arrow_comp, arrow_comp]
    exact ctx_unitor (arrow f)
  rightUnitor_naturality f := by
    apply arrow_ext; rw [arrow_comp, arrow_comp]
    exact rctx_unitor (arrow f)
  pentagon W X Y Z := by
    simp only [assoc, Functor.mapIso_hom, right_map, left_map, ← Functor.map_comp]
    exact congrArg (J A b).map (MonoidalCategory.pentagon W.of X.of Y.of Z.of)
  triangle X Y := by
    simp only [assoc, Functor.mapIso_hom, right_map, left_map, ← Functor.map_comp]
    exact congrArg (J A b).map (MonoidalCategory.triangle X.of Y.of)

theorem forward_hexagon (X Y Z : KleisliObj A b) :
    (assoc X Y Z).hom ≫ (braid X (obj Y Z)).hom ≫ (assoc Y Z X).hom =
      right (braid X Y).hom Z ≫ (assoc Y X Z).hom ≫ left Y (braid X Z).hom := by
  simp only [assoc, braid, Functor.mapIso_hom, right_map, left_map, ← Functor.map_comp]
  exact congrArg (J A b).map (BraidedCategory.hexagon_forward X.of Y.of Z.of)

theorem reverse_hexagon (X Y Z : KleisliObj A b) :
    (assoc X Y Z).inv ≫ (braid (obj X Y) Z).hom ≫ (assoc Z X Y).inv =
      left X (braid Y Z).hom ≫ (assoc X Z Y).inv ≫ right (braid X Z).hom Y := by
  simp only [assoc, braid, Functor.mapIso_inv, Functor.mapIso_hom, right_map, left_map, ← Functor.map_comp]
  exact congrArg (J A b).map (BraidedCategory.hexagon_reverse X.of Y.of Z.of)

/-- The pure swap witnesses symmetry of the separating tensor. -/
@[instance_reducible] noncomputable def symmetric :
    @SymmetricCategory (KleisliObj A b) _ (monoidal A b) := by
  letI := monoidal A b
  exact {
    braiding := braid
    braiding_naturality_right X {_ _} g := by
      apply arrow_ext; rw [arrow_comp, arrow_comp]
      exact ctx_braid X.of (arrow g)
    braiding_naturality_left f Y := by
      apply arrow_ext; rw [arrow_comp, arrow_comp]
      exact rctx_braid (arrow f) Y.of
    hexagon_forward := forward_hexagon A b
    hexagon_reverse := reverse_hexagon A b
    symmetry X Y := by
      apply arrow_ext; rw [arrow_comp]
      exact cancel_swap X.of Y.of }

end Silmaril.SSA.HeapLocal.KleisliTensor

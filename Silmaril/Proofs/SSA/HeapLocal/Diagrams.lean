module

public import Silmaril.SSA.HeapLocal.Bracketing.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {X' Y' Z' : Alg A H b}

theorem associate_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    both (both f g) h ≫ associate X' Y' Z' = associate X Y Z ≫ both f (both g h) := by
  apply box_generates_left (box_generates_left (full_generates X) Y) Z _
  simp only [image_comp, image_both, image_associate, image_pre]

theorem left_natural (f : X ⟶ Y) :
    both (𝟙 (one A H b)) f ≫ (leftUnit Y).hom = (leftUnit X).hom ≫ f := by
  apply box_generates_left (seeds_generate b (HeapSlice.unit A H)) X _
  simp only [image_comp, image_both, image_id, image_leftUnit, image_pre]

theorem right_natural (f : X ⟶ Y) :
    both f (𝟙 (one A H b)) ≫ (rightUnit Y).hom = (rightUnit X).hom ≫ f := by
  apply box_seeds_generate (full_generates X) (HeapSlice.unit A H) _
  simp only [image_comp, image_both, image_id, image_rightUnit, image_pre]

theorem pentagon (W X Y Z : Alg A H b) :
    both (associate W X Y) (𝟙 Z) ≫ associate W (tensorAlg X Y) Z ≫ both (𝟙 W) (associate X Y Z) =
      associate (tensorAlg W X) Y Z ≫ associate W X (tensorAlg Y Z) := by
  apply box_generates_left (box_generates_left (box_generates_left (full_generates W) X) Y) Z _
  simp only [image_comp, image_both, image_id, image_associate, box_pre_left, box_pre_right, image_pre]
  exact congrArg (fun k : Hom _ _ => k.comp (box (full W) (box (full X) (box (full Y) (full Z)))))
    (MonoidalCategory.pentagon W.A X.A Y.A Z.A)

theorem triangle (X Y : Alg A H b) :
    associate X (one A H b) Y ≫ both (𝟙 X) (leftUnit Y).hom = both (rightUnit X).hom (𝟙 Y) := by
  apply box_generates_left (box_seeds_generate (full_generates X) (HeapSlice.unit A H)) Y _
  simp only [image_comp, image_associate, image_pre, image_both, image_id, image_leftUnit,
    image_rightUnit, box_pre_left, box_pre_right]
  exact congrArg (fun k : Hom _ _ => k.comp (box (full X) (full Y))) (MonoidalCategory.triangle X.A Y.A)

theorem hexagon_forward (X Y Z : Alg A H b) :
    associate X Y Z ≫ exchange X (tensorAlg Y Z) ≫ associate Y Z X =
      both (exchange X Y) (𝟙 Z) ≫ associate Y X Z ≫ both (𝟙 Y) (exchange X Z) := by
  apply box_generates_left (box_generates_left (full_generates X) Y) Z _
  simp only [image_comp, image_exchange, image_associate, image_pre, image_both, image_id,
    box_pre_left, box_pre_right]
  exact congrArg (fun k : Hom _ _ => k.comp (box (full Y) (box (full Z) (full X))))
    (BraidedCategory.hexagon_forward X.A Y.A Z.A)

theorem hexagon_reverse (X Y Z : Alg A H b) :
    unassociate X Y Z ≫ exchange (tensorAlg X Y) Z ≫ unassociate Z X Y =
      both (𝟙 X) (exchange Y Z) ≫ unassociate X Z Y ≫ both (exchange X Z) (𝟙 Y) := by
  apply box_generates_right X (box_generates_left (full_generates Y) Z) _
  simp only [image_comp, image_exchange, image_unassociate, image_pre, image_both, image_id,
    box_pre_left, box_pre_right]
  exact congrArg (fun k : Hom _ _ => k.comp (box (box (full Z) (full X)) (full Y)))
    (BraidedCategory.hexagon_reverse X.A Y.A Z.A)

end Silmaril.SSA.HeapLocal.Algebra.Proofs

module

public import Silmaril.SSA.HeapLocal.Bracketing.Thms

import Silmaril.Proofs.SSA.HeapLocal.Diagrams

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {X' Y' Z' : Alg A H b}

theorem associate_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    both (both f g) h ≫ associate X' Y' Z' = associate X Y Z ≫ both f (both g h) :=
  Proofs.associate_natural f g h

theorem left_natural (f : X ⟶ Y) :
    both (𝟙 (one A H b)) f ≫ (leftUnit Y).hom = (leftUnit X).hom ≫ f :=
  Proofs.left_natural f

theorem right_natural (f : X ⟶ Y) :
    both f (𝟙 (one A H b)) ≫ (rightUnit Y).hom = (rightUnit X).hom ≫ f :=
  Proofs.right_natural f

theorem pentagon (W X Y Z : Alg A H b) :
    both (associate W X Y) (𝟙 Z) ≫ associate W (tensorAlg X Y) Z ≫ both (𝟙 W) (associate X Y Z) =
      associate (tensorAlg W X) Y Z ≫ associate W X (tensorAlg Y Z) :=
  Proofs.pentagon W X Y Z

theorem triangle (X Y : Alg A H b) :
    associate X (one A H b) Y ≫ both (𝟙 X) (leftUnit Y).hom = both (rightUnit X).hom (𝟙 Y) :=
  Proofs.triangle X Y

theorem hexagon_forward (X Y Z : Alg A H b) :
    associate X Y Z ≫ exchange X (tensorAlg Y Z) ≫ associate Y Z X =
      both (exchange X Y) (𝟙 Z) ≫ associate Y X Z ≫ both (𝟙 Y) (exchange X Z) :=
  Proofs.hexagon_forward X Y Z

theorem hexagon_reverse (X Y Z : Alg A H b) :
    unassociate X Y Z ≫ exchange (tensorAlg X Y) Z ≫ unassociate Z X Y =
      both (𝟙 X) (exchange Y Z) ≫ unassociate X Z Y ≫ both (exchange X Z) (𝟙 Y) :=
  Proofs.hexagon_reverse X Y Z

theorem factor (f : X ⟶ Y) (g : Z ⟶ W) :
    both f g = both f (𝟙 Z) ≫ both (𝟙 Y) g := by
  rw [both_comp, Category.comp_id, Category.id_comp]

end Silmaril.SSA.HeapLocal.Algebra

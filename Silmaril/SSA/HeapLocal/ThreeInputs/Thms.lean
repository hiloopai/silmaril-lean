module

public import Silmaril.SSA.HeapLocal.ThreeInputs.Defs

import Silmaril.Proofs.SSA.HeapLocal.ThreeInputs

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem triple_right (X Y Z : Alg A H b) :
    LinearRight (tensor X.A Y.A) Z (tensorAlg X (tensorAlg Y Z)) (tripleMap X Y Z) :=
  Proofs.triple_right X Y Z

theorem triple_curried (X Y Z : Alg A H b) :
    Bilinear X Y (homAlg Z (tensorAlg X (tensorAlg Y Z)))
      (curryLin Z _ (triple_right X Y Z)) :=
  Proofs.triple_curried X Y Z

/-- Factor the three-input map twice, using the internal hom at the inner step. -/
noncomputable def associate (X Y Z : Alg A H b) :
    tensorAlg (tensorAlg X Y) Z ⟶ tensorAlg X (tensorAlg Y Z) :=
  (closedEquiv _ _ _).symm (tensorDesc (triple_curried X Y Z))

theorem associate_fac (X Y Z : Alg A H b) :
    image (box (box (full X) (full Y)) (full Z)) (associate X Y Z) = tripleMap X Y Z := by
  rw [image_closed, associate, Equiv.apply_symm_apply]
  exact congrArg (applyHom Z _) (tensor_fac (triple_curried X Y Z))

/-- Use the same rotations as the slice associator to return to the initial bracketing. -/
noncomputable def unassociate (X Y Z : Alg A H b) :
    tensorAlg X (tensorAlg Y Z) ⟶ tensorAlg (tensorAlg X Y) Z :=
  exchange X (tensorAlg Y Z) ≫ associate Y Z X ≫ exchange Y (tensorAlg Z X) ≫
    associate Z X Y ≫ exchange Z (tensorAlg X Y)

noncomputable abbrev unassoc (U V D : Family A H) : Hom (tensor U (tensor V D)) (tensor (tensor U V) D) :=
  ((laws A H).associator U V D).inv

end Silmaril.SSA.HeapLocal.Algebra

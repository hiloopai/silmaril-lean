module

public import Silmaril.SSA.HeapLocal.ThreeInputs.Thms

import Silmaril.Proofs.SSA.HeapLocal.Bracketing

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {D : Family A H}

theorem image_associate (u : Chart U X) (v : Chart V Y) (w : Chart D Z) :
    image (box (box u v) w) (associate X Y Z) = (reassoc U V D).comp (box u (box v w)) :=
  Proofs.image_associate u v w

theorem image_unassociate (u : Chart U X) (v : Chart V Y) (w : Chart D Z) :
    image (box u (box v w)) (unassociate X Y Z) = (unassoc U V D).comp (box (box u v) w) :=
  Proofs.image_unassociate u v w

theorem associate_inv (X Y Z : Alg A H b) : associate X Y Z ≫ unassociate X Y Z = 𝟙 _ :=
  Proofs.associate_inv X Y Z

theorem inv_associate (X Y Z : Alg A H b) : unassociate X Y Z ≫ associate X Y Z = 𝟙 _ :=
  Proofs.inv_associate X Y Z

noncomputable def assoc (X Y Z : Alg A H b) :
    tensorAlg (tensorAlg X Y) Z ≅ tensorAlg X (tensorAlg Y Z) where
  hom := associate X Y Z
  inv := unassociate X Y Z
  hom_inv_id := associate_inv X Y Z
  inv_hom_id := inv_associate X Y Z

end Silmaril.SSA.HeapLocal.Algebra

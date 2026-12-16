module

public import Silmaril.SSA.HeapLocal.ThreeInputs.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {D : Family A H}

theorem image_associate (u : Chart U X) (v : Chart V Y) (w : Chart D Z) :
    image (box (box u v) w) (associate X Y Z) = (reassoc U V D).comp (box u (box v w)) := by
  have n : (tensorMap (tensorMap u v) w).comp (reassoc X.A Y.A Z.A) =
      (reassoc U V D).comp (tensorMap u (tensorMap v w)) :=
    MonoidalCategory.associator_naturality (C := Family A H) u v w
  have e := congrArg (tensorMap (tensorMap u v) w).comp (associate_fac X Y Z)
  rw [tripleMap, ← comp_assoc, n] at e
  exact e

theorem image_unassociate (u : Chart U X) (v : Chart V Y) (w : Chart D Z) :
    image (box u (box v w)) (unassociate X Y Z) = (unassoc U V D).comp (box (box u v) w) := by
  simp only [unassociate, image_comp, image_pre, image_exchange, image_associate]
  rfl

theorem associate_inv (X Y Z : Alg A H b) : associate X Y Z ≫ unassociate X Y Z = 𝟙 _ := by
  apply box_generates_left (box_generates_left (full_generates X) Y) Z _
  rw [image_comp, image_associate, image_pre, image_unassociate, image_id, ← comp_assoc]
  exact congrArg (fun k : Hom _ _ => k.comp _) ((laws A H).associator X.A Y.A Z.A).hom_inv_id

theorem inv_associate (X Y Z : Alg A H b) : unassociate X Y Z ≫ associate X Y Z = 𝟙 _ := by
  apply box_generates_right X (box_generates_left (full_generates Y) Z) _
  rw [image_comp, image_unassociate, image_pre, image_associate, image_id, ← comp_assoc]
  exact congrArg (fun k : Hom _ _ => k.comp _) ((laws A H).associator X.A Y.A Z.A).inv_hom_id

end Silmaril.SSA.HeapLocal.Algebra.Proofs

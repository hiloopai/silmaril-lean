module

public import Silmaril.SSA.HeapLocal.AlgebraUnit.Defs

import Silmaril.Proofs.SSA.HeapLocal.AlgebraUnit

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem drop_linear_iff (k : Chart X.A Z) :
    LinearRight (HeapSlice.unit A H) X Z ((dropLeft X.A).comp k) ↔
      (map b k).comp (act Z) = (act X).comp k :=
  Proofs.drop_linear_iff k

theorem insert_law (X : Alg A H b) :
    (map b (insertUnit X)).comp (act (tensorAlg (one A H b) X)) = (act X).comp (insertUnit X) :=
  Proofs.insert_law X

theorem drop_linear (X : Alg A H b) : LinearRight (HeapSlice.unit A H) X X (dropLeft X.A) :=
  (drop_linear_iff (full X)).mpr (action_map (𝟙 X))

noncomputable def remove (X : Alg A H b) : tensorAlg (one A H b) X ⟶ X :=
  paramDesc (drop_linear X)

noncomputable def insert (X : Alg A H b) : X ⟶ tensorAlg (one A H b) X :=
  ⟨insertUnit X, insert_law X⟩

theorem remove_fac (X : Alg A H b) : image (unitBox X) (remove X) = dropLeft X.A :=
  param_fac (drop_linear X)

noncomputable def leftUnit (X : Alg A H b) : tensorAlg (one A H b) X ≅ X where
  hom := remove X
  inv := insert X
  hom_inv_id := by
    apply box_generates_left (seeds_generate b _) X _
    exact (congrArg (fun u => image u (insert X)) (remove_fac X)).trans (insertUnit_fac X)
  inv_hom_id := hom_ext (congrArg (addLeft X.A).comp (remove_fac X))

noncomputable def rightUnit (X : Alg A H b) : tensorAlg X (one A H b) ≅ X :=
  braid X (one A H b) ≪≫ leftUnit X

theorem image_leftUnit (u : Chart U X) :
    image (box (seeds b (HeapSlice.unit A H)) u) (leftUnit X).hom = (dropLeft U).comp u :=
  congrArg (tensorMap (Hom.id _) u).comp (remove_fac X)

theorem image_rightUnit (u : Chart U X) :
    image (box u (seeds b (HeapSlice.unit A H))) (rightUnit X).hom = (dropRight U).comp u := by
  change image _ (exchange _ _ ≫ (leftUnit X).hom) = _
  rw [image_swapped, image_leftUnit]; rfl

end Silmaril.SSA.HeapLocal.Algebra

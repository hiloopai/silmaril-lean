module

public import Silmaril.SSA.HeapLocal.Generating.Thms

import Silmaril.Proofs.SSA.HeapLocal.FreeTensor

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {D : Family A H}

/-- Effectful substitution into the argument of a linear section. -/
theorem linear_subst {k : Hom (tensor U Y.A) Z.A} (h : LinearRight U Y Z k)
    (v : Arr b D V) (l : Hom V Y.A) :
    pull Z (ctx U v) ((tensorMap (Hom.id U) l).comp k) =
      (tensorMap (Hom.id U) (pull Y v l)).comp k :=
  Proofs.linear_subst h v l

theorem free_right (k : Hom (tensor U V) Z.A) :
    LinearRight U (Free b V) Z (pull Z (ctx U (Hom.id (T b V))) k) :=
  Proofs.free_right k

theorem free_unit_right (k : Hom (tensor U V) Z.A) :
    (tensorMap (Hom.id U) (seeds b V)).comp (pull Z (ctx U (Hom.id (T b V))) k) = k :=
  Proofs.free_unit_right k

theorem free_right_unique {k : Hom (tensor U (Free b V).A) Z.A}
    (h : LinearRight U (Free b V) Z k) :
    pull Z (ctx U (Hom.id (T b V))) ((tensorMap (Hom.id U) (seeds b V)).comp k) = k :=
  Proofs.free_right_unique h

theorem box_seeds_generate {u : Chart U X} (h : Generates u) (V : Family A H) :
    Generates (box u (seeds b V)) :=
  Proofs.box_seeds_generate h V

noncomputable def joinFree (b : Bool) (U V : Family A H) :
    tensorAlg (Free b U) (Free b V) ⟶ Free b (tensor U V) :=
  paramDesc (free_right (Z := Free b (tensor U V)) (seeds b (tensor U V)))

theorem joinFree_fac (b : Bool) (U V : Family A H) :
    image (box (seeds b U) (seeds b V)) (joinFree b U V) = seeds b (tensor U V) :=
  (congrArg (tensorMap (Hom.id U) (seeds b V)).comp (param_fac
    (free_right (Z := Free b (tensor U V)) (seeds b (tensor U V))))).trans (free_unit_right _)

/-- The free algebra comparison is invertible, in both modes. -/
noncomputable def freeTensor (b : Bool) (U V : Family A H) :
    tensorAlg (Free b U) (Free b V) ≅ Free b (tensor U V) where
  hom := joinFree b U V
  inv := fold (box (seeds b U) (seeds b V))
  hom_inv_id := by
    apply box_seeds_generate (seeds_generate b U) V _
    rw [image_comp, joinFree_fac, image_id]; exact unit_fold _
  inv_hom_id := by
    apply seeds_generate b (tensor U V) _
    rw [image_comp, image_id]; exact (congrArg (fun u => image u _) (unit_fold _)).trans (joinFree_fac b U V)

end Silmaril.SSA.HeapLocal.Algebra

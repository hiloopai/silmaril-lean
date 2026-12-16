module

public import Silmaril.SSA.HeapLocal.FreeFunctor.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable (b) (D : Family A H)

theorem joinFree_left (f : Hom U V) :
    both (freeMap b f) (𝟙 (Free b D)) ≫ joinFree b V D =
      joinFree b U D ≫ freeMap b (tensorMap f (Hom.id D)) := by
  apply box_seeds_generate (seeds_generate b U) D _
  simp only [image_comp, image_both, image_free, image_id, box_pre_left, image_pre, joinFree_fac]

theorem joinFree_right (f : Hom U V) :
    both (𝟙 (Free b D)) (freeMap b f) ≫ joinFree b D V =
      joinFree b D U ≫ freeMap b (tensorMap (Hom.id D) f) := by
  apply box_seeds_generate (seeds_generate b D) U _
  simp only [image_comp, image_both, image_id, image_free, box_pre_right, image_pre, joinFree_fac]

theorem joinFree_assoc (U V : Family A H) :
    both (joinFree b U V) (𝟙 (Free b D)) ≫ joinFree b (tensor U V) D ≫ freeMap b (reassoc U V D) =
      associate (Free b U) (Free b V) (Free b D) ≫ both (𝟙 (Free b U)) (joinFree b V D) ≫
        joinFree b U (tensor V D) := by
  apply box_seeds_generate (box_seeds_generate (seeds_generate b U) V) D _
  simp only [image_comp, image_both, image_id, image_associate, image_free, image_pre, joinFree_fac]

theorem joinFree_leftUnit :
    (leftUnit (Free b D)).hom = both (𝟙 (one A H b)) (𝟙 (Free b D)) ≫
      joinFree b (HeapSlice.unit A H) D ≫ freeMap b (dropLeft D) := by
  apply box_seeds_generate (seeds_generate b (HeapSlice.unit A H)) D _
  simp only [image_comp, image_both, image_id, image_free, image_leftUnit, joinFree_fac]

theorem joinFree_rightUnit :
    (rightUnit (Free b D)).hom = both (𝟙 (Free b D)) (𝟙 (one A H b)) ≫
      joinFree b D (HeapSlice.unit A H) ≫ freeMap b (dropRight D) := by
  apply box_seeds_generate (seeds_generate b D) (HeapSlice.unit A H) _
  simp only [image_comp, image_both, image_id, image_free, image_rightUnit, joinFree_fac]

theorem joinFree_swap (U V : Family A H) :
    joinFree b U V ≫ freeMap b (swap U V) = exchange (Free b U) (Free b V) ≫ joinFree b V U := by
  apply box_seeds_generate (seeds_generate b U) V _
  simp only [image_comp, image_exchange, image_free, image_pre, joinFree_fac]

private theorem pull_free (u : Arr b U V) : pull (Free b V) u (seeds b V) = u := by
  have e : (map b (seeds b V)).comp (act (Free b V)) = Hom.id (T b V) :=
    ((tripleOver A H b).monad_extend (HeapLocal.unit b V)).trans (extend_unit b V)
  rw [pull, e]; rfl

theorem joinFree_strength (U V : Family A H) :
    image (box (seeds b U) (full (Free b V))) (joinFree b U V) = strength b U V := by
  rw [joinFree, param_fac, pull_free]
  rfl

theorem joinFree_parallel (U V : Family A H) :
    restrict (joinFree b U V) = parallel b U V := by
  let Z := Free b (tensor U V)
  let k := pull Z (ctx U (Hom.id (T b V))) (seeds b (tensor U V))
  have h : LinearRight U (Free b V) Z k := free_right _
  change restrict ((closedEquiv _ _ _).symm (fold (X := homAlg (Free b V) Z) (curryLin _ _ h))) = _
  erw [restrict_closed, untranspose, fold_arrow]
  change applyHom (Free b V) Z
    ((Hom.id (T b U)).comp ((map b (curryLin _ _ h)).comp (homAct _ _))) = _
  erw [apply_effect, apply_curryLin]
  unfold k
  erw [← pull_comp, ← ktensor_right_left, pull_free]
  rfl

end Silmaril.SSA.HeapLocal.Algebra.Proofs

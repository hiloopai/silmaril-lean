module

public import Silmaril.SSA.HeapLocal.ThreeInputs.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {D E F G : Family A H}

private theorem ktensor_unit (f : Arr b U V) (D : Family A H) :
    ktensor f (HeapLocal.unit b D) = rctx f D := by
  rw [ktensor_right_left, ctx_unit, kc_unit]

private theorem unit_ktensor (U : Family A H) (f : Arr b D E) :
    ktensor (HeapLocal.unit b U) f = ctx U f := by
  rw [ktensor_right_left, rctx_unit, unit_kc]

private theorem pull_assoc (f : Arr b U V) (g : Arr b D E) (h : Arr b F G)
    (k : Chart (tensor V (tensor E G)) W) :
    pull W (ktensor (ktensor f g) h) ((reassoc V E G).comp k) =
      (reassoc U D F).comp (pull W (ktensor f (ktensor g h)) k) := by
  rw [← pull_ret, ← pull_comp, ktensor_assoc, pull_comp, pull_ret]

theorem pull_first (f : Arr b U V) (k : Chart (tensor V (tensor D F)) W) :
    pull W (rctx (rctx f D) F) ((reassoc V D F).comp k) =
      (reassoc U D F).comp (pull W (rctx f (tensor D F)) k) := by
  simpa only [ktensor_unit, rctx_unit] using pull_assoc f (HeapLocal.unit b D) (HeapLocal.unit b F) k

theorem pull_second (g : Arr b D E) (k : Chart (tensor U (tensor E F)) W) :
    pull W (rctx (ctx U g) F) ((reassoc U E F).comp k) =
      (reassoc U D F).comp (pull W (ctx U (rctx g F)) k) := by
  simpa only [ktensor_unit, unit_ktensor] using pull_assoc (HeapLocal.unit b U) g (HeapLocal.unit b F) k

theorem pull_third (h : Arr b F G) (k : Chart (tensor U (tensor D G)) W) :
    pull W (ctx (tensor U D) h) ((reassoc U D G).comp k) =
      (reassoc U D F).comp (pull W (ctx U (ctx D h)) k) := by
  simpa only [unit_ktensor, ctx_unit] using pull_assoc (HeapLocal.unit b U) (HeapLocal.unit b D) h k

theorem triple_right (X Y Z : Alg A H b) :
    LinearRight (tensor X.A Y.A) Z (tensorAlg X (tensorAlg Y Z)) (tripleMap X Y Z) := by
  rw [right_iff, tripleMap, pull_third, pull_third, pull_box_right (full X),
    pull_box_right (full X), (right_iff _ _ _ _).mp (box_linear (full Y) Z)]

private theorem apply_pull (u : Arr b U V) (k : Chart V (homAlg Y Z)) :
    applyHom Y Z (pull (homAlg Y Z) u k) = pull Z (rctx u Y.A) (applyHom Y Z k) :=
  apply_effect u k

theorem triple_curried (X Y Z : Alg A H b) :
    Bilinear X Y (homAlg Z (tensorAlg X (tensorAlg Y Z)))
      (curryLin Z _ (triple_right X Y Z)) := by
  constructor
  · erw [left_iff]
    apply applyHom_injective Z (tensorAlg X (tensorAlg Y Z))
    erw [apply_pull, apply_pull, apply_curryLin, tripleMap, pull_first, pull_first,
      (left_iff _ _ _ _).mp (box_linear_left X (box (full Y) (full Z)))]
  · erw [right_iff]
    apply applyHom_injective Z (tensorAlg X (tensorAlg Y Z))
    erw [apply_pull, apply_pull, apply_curryLin, tripleMap, pull_second, pull_second,
      pull_box_right, pull_box_right, (left_iff _ _ _ _).mp (box_linear_left Y (full Z))]

end Silmaril.SSA.HeapLocal.Algebra.Proofs

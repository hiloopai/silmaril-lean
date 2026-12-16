module

public import Silmaril.SSA.HeapLocal.Bilinear.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {U V D D' : Family A H} {X Y : Alg A H b} (Z : Alg A H b)

theorem pull_ret (u : Hom U V) (k : Hom V Z.A) : pull Z (ret b u) k = u.comp k := by
  rw [pull, ret, comp_assoc, ← fold_arrow, unit_fold]

theorem pull_comp (u : Arr b U V) (v : Arr b V D) (k : Hom D Z.A) :
    pull Z (kc u v) k = pull Z u (pull Z v k) := by
  have h := action_map (fold (X := Z) k)
  rw [fold_arrow] at h
  have e : (map b v).comp (act (Free b D)) = extend v := (tripleOver A H b).monad_extend v
  unfold pull kc
  erw [comp_assoc, ← e, comp_assoc (map b v), ← h, ← comp_assoc (map b v), ← map_comp]

theorem pull_interchange (u : Arr b U V) (v : Arr b D D') (k : Hom (tensor V D') Z.A) :
    pull Z (ctx U v) (pull Z (rctx u D') k) = pull Z (rctx u D) (pull Z (ctx V v) k) := by
  rw [← pull_comp, ← pull_comp, ← ktensor_left_right, ← ktensor_right_left]

theorem right_iff (D : Family A H) (Y : Alg A H b) (k : Hom (tensor D Y.A) Z.A) :
    LinearRight D Y Z k ↔
      pull Z (ctx D (ret b (act Y))) k = pull Z (ctx D (Hom.id (T b Y.A))) k := by
  rw [ctx_ret, pull_ret]
  rfl

theorem left_iff (X : Alg A H b) (D : Family A H) (k : Hom (tensor X.A D) Z.A) :
    LinearLeft X D Z k ↔
      pull Z (rctx (ret b (act X)) D) k = pull Z (rctx (Hom.id (T b X.A)) D) k := by
  rw [rctx_ret, pull_ret]
  rfl

theorem right_pull (u : Arr b U V) {k : Hom (tensor V Y.A) Z.A} (h : LinearRight V Y Z k) :
    LinearRight U Y Z (pull Z (rctx u Y.A) k) := by
  rw [right_iff, pull_interchange, pull_interchange, (right_iff Z V Y k).mp h]

theorem left_pull (u : Arr b U V) {k : Hom (tensor X.A V) Z.A} (h : LinearLeft X V Z k) :
    LinearLeft X U Z (pull Z (ctx X.A u) k) := by
  rw [left_iff, ← pull_interchange, ← pull_interchange, (left_iff Z X V k).mp h]

end Silmaril.SSA.HeapLocal.Algebra.Proofs

module

public import Silmaril.SSA.HeapLocal.Bilinear.Thms

import Silmaril.Proofs.SSA.HeapLocal.Actions

public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {U V D D' : Family A H} {X Y : Alg A H b} (Z : Alg A H b)

theorem pull_ret (u : Hom U V) (k : Hom V Z.A) : pull Z (ret b u) k = u.comp k :=
  Proofs.pull_ret Z u k

theorem pull_comp (u : Arr b U V) (v : Arr b V D) (k : Hom D Z.A) :
    pull Z (kc u v) k = pull Z u (pull Z v k) :=
  Proofs.pull_comp Z u v k

theorem pull_interchange (u : Arr b U V) (v : Arr b D D') (k : Hom (tensor V D') Z.A) :
    pull Z (ctx U v) (pull Z (rctx u D') k) = pull Z (rctx u D) (pull Z (ctx V v) k) :=
  Proofs.pull_interchange Z u v k

theorem right_iff (D : Family A H) (Y : Alg A H b) (k : Hom (tensor D Y.A) Z.A) :
    LinearRight D Y Z k ↔
      pull Z (ctx D (ret b (act Y))) k = pull Z (ctx D (Hom.id (T b Y.A))) k :=
  Proofs.right_iff Z D Y k

theorem left_iff (X : Alg A H b) (D : Family A H) (k : Hom (tensor X.A D) Z.A) :
    LinearLeft X D Z k ↔
      pull Z (rctx (ret b (act X)) D) k = pull Z (rctx (Hom.id (T b X.A)) D) k :=
  Proofs.left_iff Z X D k

theorem right_pull (u : Arr b U V) {k : Hom (tensor V Y.A) Z.A} (h : LinearRight V Y Z k) :
    LinearRight U Y Z (pull Z (rctx u Y.A) k) :=
  Proofs.right_pull Z u h

theorem left_pull (u : Arr b U V) {k : Hom (tensor X.A V) Z.A} (h : LinearLeft X V Z k) :
    LinearLeft X U Z (pull Z (ctx X.A u) k) :=
  Proofs.left_pull Z u h

end Silmaril.SSA.HeapLocal.Algebra

module

public import Silmaril.SSA.HeapLocal.LinearHom.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem pull_post (u : Arr b U V) (k : Hom V Y.A) (f : Y ⟶ Z) :
    pull Z u (k.comp (underlying f)) = (pull Y u k).comp (underlying f) := by
  rw [pull, map_comp, comp_assoc (map _ k), action_map f]
  rfl

theorem right_post {k : Hom (tensor U X.A) Y.A} (h : LinearRight U X Y k) (f : Y ⟶ Z) :
    LinearRight U X Z (k.comp (underlying f)) := by
  rw [LinearRight, pull_post, ← h]
  rfl

theorem flip_right {k : Hom (tensor X.A U) Z.A} (h : LinearLeft X U Z k) :
    LinearRight U X Z ((swap U X.A).comp k) := by
  rw [right_iff, ← pull_ret Z (swap U X.A), ← pull_comp, ← pull_comp, ctx_braid, ctx_braid,
    pull_comp, pull_comp, (left_iff Z X U k).mp h]

theorem flip_left {k : Hom (tensor U X.A) Z.A} (h : LinearRight U X Z k) :
    LinearLeft X U Z ((swap X.A U).comp k) := by
  rw [left_iff, ← pull_ret Z (swap X.A U), ← pull_comp, ← pull_comp, rctx_braid, rctx_braid,
    pull_comp, pull_comp, (right_iff Z U X k).mp h]

theorem pre_left (f : W ⟶ X) {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    Bilinear W Y Z ((tensorMap (underlying f) (Hom.id Y.A)).comp k) := by
  exact untranspose_bilinear (f ≫ transpose h)

theorem flip_bilinear {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    Bilinear Y X Z ((swap Y.A X.A).comp k) := by
  exact ⟨flip_left h.2, flip_right h.1⟩

theorem pre_both {D : Alg A H b} (f : W ⟶ X) (g : D ⟶ Y) {k : Hom (tensor X.A Y.A) Z.A}
    (h : Bilinear X Y Z k) : Bilinear W D Z ((tensorMap (underlying f) (underlying g)).comp k) := by
  exact pre_left f (flip_bilinear (pre_left g (flip_bilinear h)))

end Silmaril.SSA.HeapLocal.Algebra.Proofs

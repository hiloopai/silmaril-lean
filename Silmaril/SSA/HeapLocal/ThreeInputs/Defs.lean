module

public import Silmaril.SSA.HeapLocal.AlgebraUnit.Thms

/-! # Interpreting three separating inputs in heap algebras -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

/-- The generators indexed by a split into three parts, in the opposite bracketing. -/
noncomputable def tripleMap (X Y Z : Alg A H b) :
    Chart (tensor (tensor X.A Y.A) Z.A) (tensorAlg X (tensorAlg Y Z)) :=
  (reassoc X.A Y.A Z.A).comp (box (full X) (box (full Y) (full Z)))

theorem box_right (u : Chart U X) (v : Chart V Y) :
    box u v = (tensorMap (Hom.id U) v).comp (box u (full Y)) := rfl

theorem box_left (u : Chart U X) (v : Chart V Y) :
    box u v = (tensorMap u (Hom.id V)).comp (box (full X) v) := rfl

theorem pull_box_right {D : Family A H} (u : Chart U X) (v : Chart V Y) (f : Arr b D V) :
    pull (tensorAlg X Y) (ctx U f) (box u v) = box u (pull Y f v) :=
  linear_subst (box_linear u Y) f v

theorem box_linear_left (X : Alg A H b) (v : Chart V Y) :
    LinearLeft X V (tensorAlg X Y) (box (full X) v) := by
  have h := left_pull (tensorAlg X Y) (ret b v) (generators_bilinear X Y).1
  rw [ctx_ret, pull_ret] at h
  exact h

end Silmaril.SSA.HeapLocal.Algebra

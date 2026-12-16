module

public import Silmaril.SSA.HeapLocal.Power.Defs

import Silmaril.Proofs.SSA.HeapLocal.Power

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  (Y Z : Alg A H b) {U V : Family A H}

theorem sections_iff (f : Hom U (wand Y.A Z.A)) :
    (∀ u, linearSections Y Z (f u)) ↔ LinearRight U Y Z (uncurry f) :=
  Proofs.sections_iff Y Z f

theorem applyHom_injective : Function.Injective (applyHom (U := U) Y Z) :=
  Proofs.applyHom_injective Y Z

theorem applyHom_linear (f : Hom U (homBase Y Z)) : LinearRight U Y Z (applyHom Y Z f) :=
  (sections_iff Y Z (f.comp (includeHom Y Z))).mp fun u => (f u).property

theorem eval_linear : LinearRight (homBase Y Z) Y Z (eval Y Z) :=
  applyHom_linear Y Z (Hom.id _)

noncomputable def curryLin {f : Hom (tensor U Y.A) Z.A} (h : LinearRight U Y Z f) :
    Hom U (homBase Y Z) :=
  (linearSections Y Z).factor (curry f) ((sections_iff Y Z _).mpr h)

theorem apply_curryLin {f : Hom (tensor U Y.A) Z.A} (h : LinearRight U Y Z f) :
    applyHom Y Z (curryLin Y Z h) = f := rfl

/-- Run the computation returning a function while carrying its argument as a frame. -/
noncomputable def homAct : Hom (T b (homBase Y Z)) (homBase Y Z) :=
  curryLin Y Z (right_pull Z (Hom.id (T b (homBase Y Z))) (eval_linear Y Z))

theorem apply_action (u : Arr b U (homBase Y Z)) :
    applyHom Y Z (u.comp (homAct Y Z)) = pull Z (rctx u Y.A) (eval Y Z) := rfl

end Silmaril.SSA.HeapLocal.Algebra

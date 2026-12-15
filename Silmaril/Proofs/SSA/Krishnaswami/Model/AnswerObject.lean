module

public import Silmaril.SSA.Krishnaswami.Model.AnswerObject.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/AnswerObject.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

theorem proof_evalBoth_not_mul {R : Type} [Monoid R] {x y : R} (h : x * y ≠ y * x) :
    ¬ ∀ k k' : Bool → R, evalBoth (fun a => k a * k' a) = evalBoth k * evalBoth k' := by
  intro hom
  have e := hom (fun a => if a then y else 1) (fun a => if a then 1 else x)
  simp [evalBoth] at e
  exact h e

end SSA

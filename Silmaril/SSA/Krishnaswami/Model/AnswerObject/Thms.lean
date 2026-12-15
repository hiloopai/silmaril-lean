module

public import Silmaril.SSA.Krishnaswami.Model.AnswerObject.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.AnswerObject

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/AnswerObject.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

/-- proofs.md §8.11 in general form: if `x y ≠ y x` in a monoid `R`, then `e` does not preserve
products, for the pointwise product on `R^A`. -/
theorem evalBoth_not_mul {R : Type} [Monoid R] {x y : R} (h : x * y ≠ y * x) :
    ¬ ∀ k k' : Bool → R, evalBoth (fun a => k a * k' a) = evalBoth k * evalBoth k' :=
  proof_evalBoth_not_mul h

/-- A monoid in which the hypothesis holds: lists under concatenation. -/
theorem evalBoth_not_mul_list :
    ¬ ∀ k k' : Bool → List Bool,
      (k false ++ k' false) ++ (k true ++ k' true) = (k false ++ k true) ++ (k' false ++ k' true) := by
  intro hom
  have e := hom (fun a => if a then [true] else []) (fun a => if a then [] else [false])
  simp at e

end SSA

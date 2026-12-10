module

public import Silmaril.Logic.Lem.Recursion.Spine.Match

/-! # Ordered patterns for the curried list split -/

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Proofs

open Core
open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding} (o : Origin w s b)
    {I : TypeModel} [Observations] (N : Model (w.frag.sum (decl o.sig.result)))
    (std : N.reduct (w.data.comp Hom.left) = Data.model)

theorem first (δ : TyEnv o.sig.params.length) (xs : List (Val δ o.elt)) :
    ∃ i, Lem.Pattern.First (l := []) (a := .list o.elt) δ (emptyEnv δ)
      xs (o.matrix N std) i (o.arms.value N δ xs) := by
  cases xs with
  | nil =>
    refine ⟨0, ?_⟩
    dsimp only [Origin.matrix, Arms.value, Term.value]
    erw [← show (o.arms.nil.map Hom.left).eval (N.sum Lem.Pattern.Primitives.model) δ (emptyEnv δ) =
      o.arms.nil.eval N δ (emptyEnv δ) from Term.eval_map ..]
    exact .hit ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | cons x xs =>
    refine ⟨1, ?_⟩
    dsimp only [Origin.matrix, Arms.value]
    apply Lem.Pattern.First.skip (by rintro ⟨_, _, ⟨bad, _⟩, _⟩; cases bad)
    let σ := ((emptyEnv δ).push x).push (a := .list o.elt) xs
    erw [← show (o.arms.cons.map Hom.left).eval (N.sum Lem.Pattern.Primitives.model) δ σ =
      o.arms.cons.eval N δ σ from Term.eval_map ..]
    apply Lem.Pattern.First.hit
    exact (Pat.matches_cons ..).mpr ⟨x, xs, rfl, (emptyEnv δ).push x, rfl, rfl⟩

end Silmaril.Logic.Lem.Recursion.Spine.Proofs

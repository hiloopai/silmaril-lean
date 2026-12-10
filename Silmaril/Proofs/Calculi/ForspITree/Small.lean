module

public import Silmaril.Calculi.ForspITree.Defs
public import Mathlib.Logic.Small.Basic

/-! # Smallness of the reply-indexed Forsp signature -/

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot

variable {S D P W A : Type}

private theorem smallLayer {X : Type 1} [Small.{0} X] :
    Small.{0} (Part (ITree.Visible (Event S D P W) A X)) := by
  let embed : Unit ⊕ A ⊕ (P × ListStore S D P W × (Reply S D P W → X)) →
      Part (ITree.Visible (Event S D P W) A X)
    | .inl _ => Part.none
    | .inr (.inl a) => Part.some (.ret a)
    | .inr (.inr (p, s, k)) => Part.some (.vis (.prim p s) k)
  apply small_of_surjective (f := embed)
  intro t
  by_cases h : t = Part.none
  · exact ⟨.inl (), h.symm⟩
  obtain ⟨v, rfl⟩ := Part.ne_none_iff.mp h
  cases v with
  | ret a => exact ⟨.inr (.inl a), rfl⟩
  | vis e k => cases e with
    | prim p s => exact ⟨.inr (.inr (p, s, k)), rfl⟩

theorem smallTree : Small.{0} (ITree.Tree (Event S D P W) A) := by
  have : ∀ n, Small.{0} (ITree.Approx (Event S D P W) A n) := by
    intro n
    induction n with
    | zero => change Small.{0} PUnit.{2}; infer_instance
    | succ n ih => exact @smallLayer S D P W A _ ih
  exact small_of_injective (f := ITree.Tree.observe) fun _ _ h =>
    ITree.Tree.ext (congrFun h)

end Silmaril.Calculi.ForspITree.Proofs

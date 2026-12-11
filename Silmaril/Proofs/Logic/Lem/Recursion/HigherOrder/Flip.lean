module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.Proofs
open Core

theorem depends : Local (functional false) (measure rank).rel := by
  intro x f g same
  cases x
  · exact same true (show 0 < 1 by decide)
  · rfl

theorem separates {Φ : (Bool → Bool) → Bool → Bool} (h : Φ = functional true) :
    (fun _ => false) = Φ (fun _ => false) ∧ Bool.not = Φ Bool.not ∧
      ¬ ∃ r, WellFounded r ∧ Local Φ r := by
  subst Φ
  have a : (fun _ => false) = functional true (fun _ => false) := by funext b; cases b <;> rfl
  have b : Bool.not = functional true Bool.not := by funext b; cases b <;> rfl
  refine ⟨a, b, ?_⟩
  rintro ⟨_, wf, h⟩
  exact Bool.false_ne_true (congrFun (h.unique wf a b) false)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.Proofs

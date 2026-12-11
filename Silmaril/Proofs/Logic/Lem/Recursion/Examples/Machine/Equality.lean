module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning

/-! # The equality replacement used by both mathematical selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
open Classical

noncomputable def equal {α : Type} (x y : α) : Bool :=
  decide (∀ p : α → Bool, (if p x then p y else true) = true)

theorem equal_iff {α : Type} (x y : α) : equal x y = true ↔ x = y := by
  unfold equal
  rw [decide_eq_true_eq]
  constructor
  · intro h
    simpa using h (fun v => decide (x = v))
  · rintro rfl p
    cases p x <;> rfl

end Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs

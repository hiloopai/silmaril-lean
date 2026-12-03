module

import Silmaril.Prelude.PossibleString.Interval

namespace Silmaril.PossibleString.Interval.Tests

open Silmaril.PossibleString

example : (3 : Nat) ∈ (⟨2, 5⟩ : Interval) := by decide
example : (5 : Nat) ∉ (⟨2, 5⟩ : Interval) := by decide
example : (⟨2, 5⟩ : Interval).Nonempty := by decide
example : ¬ (⟨4, 4⟩ : Interval).Nonempty := by decide
example : ¬ (⟨7, 3⟩ : Interval).Nonempty := by decide
example : (⟨2, 5⟩ : Interval).toFinset = {2, 3, 4} := by decide
example : (⟨2, 2⟩ : Interval).toFinset = ∅ := by decide
example : (⟨7, 3⟩ : Interval).length = 0 := by decide

-- Membership at a high address does not enumerate the interval.
example : (2 ^ 64 + 5 : Nat) ∈ (⟨2 ^ 64, 2 ^ 64 + 10⟩ : Interval) := by decide
example : (2 ^ 64 + 5 : Nat) ∈ (⟨2 ^ 64, 2 ^ 64 + 10⟩ : Interval).toSet := by simp
example : (⟨2 ^ 64, 2 ^ 64 + 10⟩ : Interval).toFinset.card = 10 := by simp [Interval.length]

-- Structural containment versus inclusion of points.
example : (⟨2, 5⟩ : Interval).Contains ⟨3, 4⟩ := by decide
example : ¬ (⟨0, 3⟩ : Interval).Contains ⟨5, 5⟩ := by decide
example : (⟨5, 5⟩ : Interval).toSet ⊆ (⟨0, 3⟩ : Interval).toSet := by
  intro x hx
  simp at hx
  omega

-- Adjacent and separated intervals.
example : (⟨2, 5⟩ : Interval).Adjacent ⟨5, 7⟩ := by decide
example : (⟨2, 5⟩ : Interval).Separated ⟨6, 7⟩ := by decide
example : ¬ (⟨2, 5⟩ : Interval).Separated ⟨5, 7⟩ := by decide
example : (⟨2, 5⟩ : Interval).toFinset ∩ (⟨5, 7⟩ : Interval).toFinset = ∅ := by decide
example : (⟨2, 5⟩ : Interval).toFinset ∪ (⟨5, 7⟩ : Interval).toFinset =
    (⟨2, 7⟩ : Interval).toFinset :=
  Interval.adjacent_union _ _ (by decide) (by decide) rfl
example : (⟨2, 5⟩ : Interval).toFinset =
    (⟨2, 3⟩ : Interval).toFinset ∪ (⟨3, 5⟩ : Interval).toFinset :=
  Interval.splitAt_fst_union_snd _ _ (by decide)

-- Absolute spans.
example : Interval.ofAbsolute ⟨4, 3⟩ = ⟨4, 7⟩ := rfl
example : (⟨4, 7⟩ : Interval).toAbsolute? = some ⟨4, 3⟩ := by decide
example : (⟨7, 4⟩ : Interval).toAbsolute? = none := by decide

end Silmaril.PossibleString.Interval.Tests

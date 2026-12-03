module

import Silmaril.Prelude.PossibleString.Interval.Thms

@[expose] public section
namespace Silmaril.PossibleString

open Silmaril.PossibleString.Interval

example : (3 : Nat) ∈ (⟨2, 5⟩ : Interval) := by exact ⟨by decide, by decide⟩
example : (5 : Nat) ∉ (⟨2, 5⟩ : Interval) := by decide
example : (⟨2, 5⟩ : Interval).Nonempty := by decide
example : ¬ (⟨4, 4⟩ : Interval).Nonempty := by decide
example : (⟨2, 5⟩ : Interval).toFinset = {2, 3, 4} := by decide
example : (⟨2, 2⟩ : Interval).toFinset = ∅ := by decide
example : (⟨2, 5⟩ : Interval).Contains ⟨3, 4⟩ := by exact ⟨by decide, by decide⟩
example : (⟨2, 5⟩ : Interval).toFinset ∩ (⟨5, 7⟩ : Interval).toFinset = ∅ := by decide
example : (⟨2, 5⟩ : Interval).toFinset ∪ (⟨5, 7⟩ : Interval).toFinset =
    (⟨2, 7⟩ : Interval).toFinset := by
  exact Interval.adjacent_union _ _ (by decide) (by decide) rfl
example : (⟨2, 5⟩ : Interval).toFinset =
    (⟨2, 3⟩ : Interval).toFinset ∪ (⟨3, 5⟩ : Interval).toFinset := by
  exact Interval.splitAt_fst_union_snd _ _ (by decide)

end Silmaril.PossibleString

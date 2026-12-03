module

import Silmaril.Prelude.PossibleString.Footprint.Interval

namespace Silmaril.PossibleString.Footprint.Interval.Tests

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

-- Membership is decided from the endpoints, including address zero.
example : (0 : Nat) ∈ ofInterval ⟨0, 1⟩ := by decide
example : (1 : Nat) ∉ ofInterval ⟨0, 1⟩ := by decide
example : (2 ^ 64 + 5 : Nat) ∈ ofInterval ⟨2 ^ 64, 2 ^ 64 + 10⟩ := by decide

-- Empty and reversed intervals have empty footprints; `⟨0, 0⟩` is not `single 0`.
example : ofInterval ⟨0, 0⟩ = ⊥ := ofInterval_self 0
example : ofInterval ⟨7, 3⟩ = ⊥ := ofInterval_eq_bot_iff.2 (by decide)
example : ofInterval ⟨0, 0⟩ ≠ single 0 := by rw [ofInterval_self]; exact (single_ne_bot 0).symm
example : single 0 = ofInterval ⟨0, 1⟩ := single_eq_ofInterval 0

-- Clipping a window `[2, 10)` to a region `[6, 20)`.
example : ofInterval ⟨2, 10⟩ ⊓ ofInterval ⟨6, 20⟩ = ofInterval ⟨6, 10⟩ := ofInterval_inf _ _
-- Clipping to a separated region leaves nothing.
example : ofInterval ⟨2, 4⟩ ⊓ ofInterval ⟨6, 20⟩ = ⊥ := by
  rw [ofInterval_inf]; exact ofInterval_eq_bot_iff.2 (by decide)

-- Adjacent intervals are disjoint and join; a hole between separated intervals stays.
example : Disjoint (ofInterval ⟨0, 3⟩) (ofInterval ⟨3, 5⟩) :=
  disjoint_ofInterval_of_adjacent (Or.inl rfl)
-- Adjacent is not touching: `[0, 3)` and `[3, 5)` share no address.
example : (⟨0, 3⟩ : Interval).Adjacent ⟨3, 5⟩ := by decide
example : ¬ Touches (ofInterval ⟨0, 3⟩) (ofInterval ⟨3, 5⟩) :=
  not_touches_ofInterval_of_adjacent (Or.inl rfl)
-- Overlapping intervals touch at their shared address.
example : Touches (ofInterval ⟨0, 4⟩) (ofInterval ⟨3, 5⟩) := ⟨3, by decide, by decide⟩
example : ofInterval ⟨0, 3⟩ ⊔ ofInterval ⟨3, 5⟩ = ofInterval ⟨0, 5⟩ :=
  ofInterval_sup_of_adjacent (by decide) (by decide) rfl
example : (3 : Nat) ∉ ofInterval ⟨0, 3⟩ ⊔ ofInterval ⟨4, 5⟩ := by simp

-- Splitting tiles; a cut at an endpoint gives one empty part.
example : Tiles (fun b : Bool => bif b then ofInterval ⟨2, 2⟩ else ofInterval ⟨2, 6⟩)
    (ofInterval ⟨2, 6⟩) := tiles_splitAt ⟨2, 6⟩ 2 (by decide)

-- Finite sets and bounds.
example : (ofInterval ⟨2, 5⟩).toFinset (finite_ofInterval _) = {2, 3, 4} := by
  rw [toFinset_ofInterval]; decide
example : (ofFinset {0, 2}).BoundedBy 3 ↔ ofFinset {0, 2} ≤ ofInterval ⟨0, 3⟩ :=
  boundedBy_iff_le_ofInterval

end Silmaril.PossibleString.Footprint.Interval.Tests

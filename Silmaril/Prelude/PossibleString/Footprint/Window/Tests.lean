module

import Silmaril.Prelude.PossibleString.Footprint.Window

namespace Silmaril.PossibleString.Footprint.Window.Tests

open Silmaril.PossibleString Silmaril.Footprint Silmaril.Interval

/-- Data at addresses 0 and 2, with a hole at 1 and nothing from 3 on. -/
def data : Point Nat := fun i => if i = 0 ∨ i = 2 then {i} else ∅

theorem ofSupport_data : ofSupport data = ofFinset {0, 2} := by
  ext i; by_cases h : i = 0 ∨ i = 2 <;> simp [data, h]

/-- A read of `[0, 5)` covers five addresses but observes only two: the hole at 1 and
the addresses past the data are not in its actual support. -/
example : declared (pointWindow data 0 5) = ofInterval ⟨0, 5⟩ := rfl
example : ofWindow (pointWindow data 0 5) = ofFinset {0, 2} := by
  rw [ofWindow_pointWindow, ofSupport_data]; ext i; simp; omega

/-- A read of `[3, 7)` lies past the data: its declared range is nonempty, its actual
support is empty. -/
example : declared (pointWindow data 3 4) ≠ ⊥ := by
  rw [declared_pointWindow, Ne, ofInterval_eq_bot_iff, not_not]; decide
example : ofWindow (pointWindow data 3 4) = ⊥ := by
  rw [ofWindow_pointWindow, ofSupport_data]; ext i; simp; omega

/-- A zero-length read at address zero has empty declared range and support. -/
example : ofWindow (pointWindow data 0 0) = ⊥ := by
  rw [ofWindow_pointWindow, ofInterval_self, inf_bot_eq]
example : declared (emptyWindow (α := Nat) 0) = ⊥ := declared_emptyWindow 0

/-- Clipping the read of `[0, 5)` to `{2, 3}` keeps its declared range and leaves
only address 2 in its support. -/
example : declared (clipWindow (ofFinset {2, 3}) (pointWindow data 0 5)) = ofInterval ⟨0, 5⟩ :=
  rfl
example : ofWindow (clipWindow (ofFinset {2, 3}) (pointWindow data 0 5)) = single 2 := by
  rw [ofWindow_clipWindow, ofWindow_pointWindow, ofSupport_data]; ext i; simp; omega

/-- An overwrite of `[10, 20)` does not change a read of `[0, 5)`. -/
example (q : Point Nat) :
    pointWindow (Silmaril.PossibleString.Footprint.overwrite (ofInterval ⟨10, 20⟩) q data) 0 5 = pointWindow data 0 5 :=
  pointWindow_overwrite_of_disjoint
    (disjoint_iff.2 (by rw [ofInterval_inf]; exact ofInterval_eq_bot_iff.2 (by decide))) q data

/-- A zero stride samples address 0 three times. -/
example : declaredStrided (strideWindow data 0 0 3) = single 0 :=
  declaredStrided_strideWindow_zero data 0 3 (by decide)

end Silmaril.PossibleString.Footprint.Window.Tests

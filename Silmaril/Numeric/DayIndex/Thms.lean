module

public import Silmaril.Numeric.DayIndex.Defs

public section

namespace Silmaril.Numeric.DayIndex

@[simp] theorem ofFixedDay_toFixedDay (day : DayIndex) : ofFixedDay (toFixedDay day) = day := by
  simp [ofFixedDay, toFixedDay]

@[simp] theorem toFixedDay_ofFixedDay (fixed : Int) : toFixedDay (ofFixedDay fixed) = fixed := by
  simp [ofFixedDay, toFixedDay]

theorem toFixedDay_add (day : DayIndex) (offset : Int) :
    toFixedDay (day + offset) = toFixedDay day + offset :=
  Int.add_right_comm day offset 719163

theorem weekday_bounds (day : DayIndex) : 1 ≤ weekday day ∧ weekday day ≤ 7 := by
  unfold weekday
  unfold DayIndex at *
  omega

theorem weekday_eq_fixedDay (day : DayIndex) : weekday day = (toFixedDay day - 1) % 7 + 1 := by
  unfold weekday toFixedDay
  omega

theorem weekday_add (day : DayIndex) (offset : Int) :
    weekday (day + offset) = (weekday day - 1 + offset) % 7 + 1 := by
  unfold weekday
  rw [Int.add_right_comm day offset 3, Int.add_sub_cancel, Int.emod_add_emod]

theorem weekday_shift (day : DayIndex) (weeks : Int) : weekday (day + 7 * weeks) = weekday day := by
  unfold weekday
  unfold DayIndex at *
  omega

end Silmaril.Numeric.DayIndex

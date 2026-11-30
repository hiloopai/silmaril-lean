module

import Silmaril.Numeric.BenJoffeFastDate64.Thms
import Silmaril.Numeric.Gregorian.Thms

/-! # Wide decoder regression vectors

Both compile-time profiles are checked against concrete fields and the
Gregorian spec. The two adjacent failures delimit the interval.
-/

namespace Silmaril.Numeric.BenJoffeFastDate64

open Gregorian (CivilDate)

private def vectors : List (Int × CivilDate) :=
  [ (minDay, ⟨-1890599303900, 3, 1⟩)
  , (minDay + 1, ⟨-1890599303900, 3, 2⟩)
  , (-719470, ⟨0, 2, 28⟩)
  , (-719469, ⟨0, 2, 29⟩)
  , (-719468, ⟨0, 3, 1⟩)
  , (-25509, ⟨1900, 2, 28⟩)
  , (-25508, ⟨1900, 3, 1⟩)
  , (-1, ⟨1969, 12, 31⟩)
  , (0, ⟨1970, 1, 1⟩)
  , (1, ⟨1970, 1, 2⟩)
  , (11015, ⟨2000, 2, 28⟩)
  , (11016, ⟨2000, 2, 29⟩)
  , (11017, ⟨2000, 3, 1⟩)
  , (47540, ⟨2100, 2, 28⟩)
  , (47541, ⟨2100, 3, 1⟩)
  , (maxDay - 1, ⟨1890599308000, 2, 28⟩)
  , (maxDay, ⟨1890599308000, 2, 29⟩) ]

private def checkVector (profile : Profile) (entry : Int × CivilDate) : Bool :=
  let (day, date) := entry
  decide (InRange day ∧ decode profile day = date ∧ encode date = day ∧
    decodeWord profile (BitVec.ofInt 64 day) = date)

example : vectors.all (checkVector .arm) = true := by decide +kernel
example : vectors.all (checkVector .other) = true := by decide +kernel

private def below : Int := minDay - 1
private def above : Int := maxDay + 1
private def lowerCandidate : CivilDate := ⟨-1890599303900, 2, 29⟩
private def upperCandidate : CivilDate := ⟨853526005011, 10, 22⟩

example : ¬ InRange below ∧ ¬ InRange above := by decide +kernel
example : lowerCandidate.toEpochDay? = none := by
  have nonleap : Gregorian.isLeapYear (-1890599303900) = false := by
    have h : ¬ Gregorian.isLeapYear (-1890599303900) = true := by
      rw [Gregorian.isLeapYear_iff]
      decide
    exact Bool.eq_false_iff.mpr h
  rw [CivilDate.toEpochDay?_eq_none_iff]
  simp [lowerCandidate, CivilDate.Valid, Gregorian.daysInMonth_eq, nonleap]

private theorem lowerReference : CivilDate.ofEpochDay below = ⟨-1890599303900, 2, 28⟩ := by
  apply CivilDate.ofEpochDay_toEpochDay?
  rw [encode_eq (by simp [CivilDate.Valid, Gregorian.daysInMonth_eq]; split <;> decide)]
  decide +kernel

private theorem upperReference : CivilDate.ofEpochDay above = ⟨1890599308000, 3, 1⟩ := by
  apply CivilDate.ofEpochDay_toEpochDay?
  rw [encode_eq (by simp [CivilDate.Valid, Gregorian.daysInMonth_eq])]
  decide +kernel

example (profile : Profile) :
    decodeWord profile (BitVec.ofInt 64 below) = lowerCandidate ∧
      decodeWord profile (BitVec.ofInt 64 above) = upperCandidate ∧
      decodeWord profile (BitVec.ofInt 64 below) ≠ CivilDate.ofEpochDay below ∧
      decodeWord profile (BitVec.ofInt 64 above) ≠ CivilDate.ofEpochDay above := by
  rw [lowerReference, upperReference]
  cases profile <;> decide +kernel

example : (BitVec.ofInt 64 dayShift - BitVec.ofInt 64 above).toNat = 2 ^ 64 - 1 := by decide +kernel

end Silmaril.Numeric.BenJoffeFastDate64

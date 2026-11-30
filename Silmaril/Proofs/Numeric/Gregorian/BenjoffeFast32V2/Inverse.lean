module

public import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
import Silmaril.Numeric.Gregorian.Joffe.Thms
import Init.Data.SInt.Lemmas

/-! The source inverse is common to all profiles. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2

theorem encode_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) := by
  cases h : date.toEpochDay? with
  | none => exact False.elim ((CivilDate.toEpochDay?_eq_none_iff date).mp h valid)
  | some day => exact congrArg some (Joffe.encode_eq_toEpochDay h).symm

private theorem input_bounds {date : CivilDate} {day : Int}
    (encoded : date.toEpochDay? = some day) (range : FitsInt32 day) :
    -5877641 ≤ date.year ∧ date.year ≤ 5881580 := by
  obtain ⟨lo, hi⟩ := range
  have br := CivilDate.ofEpochDay_year_eq_iff.mp
    (congrArg CivilDate.year (CivilDate.ofEpochDay_toEpochDay? encoded))
  unfold yearStart at br
  dsimp only at br
  obtain ⟨_, _⟩ := br
  omega

theorem encodeCpp_signed_fits {date : CivilDate} {day : Int}
    (encoded : date.toEpochDay? = some day) (range : FitsInt32 day) :
    FitsInt32 date.year ∧ FitsInt32 (date.year + 5880000) ∧
    FitsInt32 (979 * (date.month : Int)) ∧
    FitsInt32 (979 * (date.month : Int) + if date.month ≤ 2 then 8829 else -2919) := by
  have year := input_bounds encoded range
  have valid := (CivilDate.ofEpochDay_toEpochDay? encoded) ▸ CivilDate.ofEpochDay_valid day
  obtain ⟨lo, hi, _, _⟩ := valid
  unfold FitsInt32
  split <;> omega

theorem encodeCpp_exact {date : CivilDate} {day : Int}
    (encoded : date.toEpochDay? = some day) (range : FitsInt32 day) : encodeCpp date = day := by
  have valid := (CivilDate.ofEpochDay_toEpochDay? encoded) ▸ CivilDate.ofEpochDay_valid day
  have ⟨monthLo, monthHi, dayLo, dayHi⟩ := valid
  have dayMax : date.day ≤ 31 := by
    rw [daysInMonth_eq, ite_eq_left ⟨monthLo, monthHi⟩] at dayHi
    split at dayHi
    · split at dayHi <;> omega
    · split at dayHi <;> omega
  have yearFits := (encodeCpp_signed_fits encoded range).1
  have yearWord := Int32.toInt_ofInt_of_le yearFits.1 yearFits.2
  have monthWord : (UInt32.ofNat date.month).toNat = date.month :=
    UInt32.toNat_ofNat_of_lt' (by change date.month < 4294967296; omega)
  have dayWord : (UInt32.ofNat date.day).toNat = date.day :=
    UInt32.toNat_ofNat_of_lt' (by change date.day < 4294967296; omega)
  have observed :
      (⟨(Int32.ofInt date.year).toInt, (UInt32.ofNat date.month).toNat,
        (UInt32.ofNat date.day).toNat⟩ : CivilDate).toEpochDay? = some day := by
    rw [yearWord, monthWord, dayWord]
    exact encoded
  exact Joffe.encodeWord_eq_toEpochDay _ _ _ observed range.1 (by have := range.2; omega)

end Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2

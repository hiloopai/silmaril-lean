module

public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
import Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences.Mathematical
import Silmaril.Numeric.Gregorian.Thms

/-! Arithmetic bounds and refinement for the fixed-width source expressions. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.DateConversionReferences
open Silmaril.Numeric.Gregorian.DateConversionReferences.Internal (unsigned signed32)

private theorem u16 {x : Int} (h : 0 ≤ x ∧ x < 65536) : unsigned 16 x = x :=
  Int.emod_eq_of_lt h.1 h.2

private theorem u32 {x : Int} (h : 0 ≤ x ∧ x < 4294967296) : unsigned 32 x = x :=
  Int.emod_eq_of_lt h.1 h.2

private theorem u64 {x : Int} (h : 0 ≤ x ∧ x < 18446744073709551616) : unsigned 64 x = x :=
  Int.emod_eq_of_lt h.1 h.2

private theorem signed32_eq {x : Int} (h : -2147483648 ≤ x ∧ x < 2147483648) :
    signed32 x = x := by
  change (if x % 4294967296 < 2147483648 then x % 4294967296
    else x % 4294967296 - 4294967296) = x
  by_cases nonneg : 0 ≤ x
  · rw [Int.emod_eq_of_lt nonneg (by omega), ite_eq_left h.2]
  · have modEq : x % 4294967296 = x + 4294967296 := by
      rw [← Int.add_emod_right x 4294967296, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [modEq, ite_eq_right (by omega)]
    omega

private theorem day_le_31 {date : CivilDate} (valid : date.Valid) : date.day ≤ 31 := by
  have hi := valid.2.2.2
  rw [daysInMonth_eq, ite_eq_left ⟨valid.1, valid.2.1⟩] at hi
  split at hi
  · split at hi <;> omega
  · split at hi <;> omega

theorem boostEncodeRefines {date : CivilDate} (valid : date.Valid) (range : Boost.DateRange date) :
    Boost.encodeCpp? date = some (Boost.julianDay date - Boost.unixJulianDay) := by
  have monthLo := valid.1
  have monthHi := valid.2.1
  have dayLo := valid.2.2.1
  have yearLo := range.1
  have yearHi := range.2
  have dayHi := day_le_31 valid
  let a := (14 - (date.month : Int)) / 12
  let y := date.year + 4800 - a
  let m := (date.month : Int) + 12 * a - 3
  have aFit : 0 ≤ a ∧ a ≤ 1 := by dsimp [a]; omega
  have yFit : 6199 ≤ y ∧ y ≤ 14799 := by dsimp [y]; omega
  have mFit : 0 ≤ m ∧ m < 12 := by dsimp [m, a]; omega
  have jFit : 0 ≤ Boost.julianDay date ∧ Boost.julianDay date < 4294967296 := by
    change 0 ≤ (↑date.day + (153 * m + 2) / 5 + 365 * y + y / 4 - y / 100 +
      y / 400 - 32045) ∧ _ < _
    change _ ∧ (↑date.day + (153 * m + 2) / 5 + 365 * y + y / 4 - y / 100 +
      y / 400 - 32045) < _
    omega
  unfold Boost.encodeCpp?
  rw [ite_eq_left ⟨valid, range⟩, Int.tdiv_eq_ediv_of_nonneg (by omega :
    0 ≤ 14 - (date.month : Int))]
  dsimp only
  rw [u16 (x := a) (by omega)]
  rw [u16 (x := m) (by omega), u16 (x := y) (by omega)]
  simp only [Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ 153 * m + 2 by omega),
    Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ y by omega)]
  exact congrArg (fun j => some (j - Boost.unixJulianDay)) (u32 jFit)

theorem boostDecodeRefines {day : Int} (range : Boost.DayRange day) :
    Boost.decodeCpp? day = some (Boost.decode day) := by
  have lo := range.1
  have hi := range.2
  let j := day + Boost.unixJulianDay
  let a := j + 32044
  let b := (4 * a + 3) / 146097
  let c := a - (146097 * b) / 4
  let d := (4 * c + 3) / 1461
  let e := c - (1461 * d) / 4
  let m := (5 * e + 2) / 153
  have jFit : 0 ≤ j ∧ j < 6000000 := by dsimp [j, Boost.unixJulianDay]; omega
  have aFit : 2264444 ≤ a ∧ a < 6100000 := by dsimp [a, j, Boost.unixJulianDay]; omega
  have bFit : 61 ≤ b ∧ b < 168 := by dsimp [b]; omega
  have cFit : 0 ≤ c ∧ c ≤ 36524 := by dsimp [c, b]; omega
  have dFit : 0 ≤ d ∧ d < 100 := by dsimp [d]; omega
  have eFit : 0 ≤ e ∧ e ≤ 365 := by dsimp [e, d]; omega
  have mFit : 0 ≤ m ∧ m < 12 := by dsimp [m]; omega
  have outYear : 0 ≤ 100 * b + d - 4800 + m / 10 ∧
      100 * b + d - 4800 + m / 10 < 65536 := by omega
  have outMonth : 0 ≤ m + 3 - 12 * (m / 10) ∧ m + 3 - 12 * (m / 10) < 65536 := by omega
  have outDay : 0 ≤ e - (153 * m + 2) / 5 + 1 ∧ e - (153 * m + 2) / 5 + 1 < 65536 := by
    dsimp [m]
    omega
  unfold Boost.decodeCpp?
  rw [ite_eq_left range]
  dsimp only
  rw [u32 (x := j) (by omega), u32 (x := a) (by omega),
    u32 (x := 4 * a + 3) (by omega), u32 (x := 146097 * b) (by omega),
    u32 (x := c) (by omega), u32 (x := 4 * c + 3) (by omega),
    u32 (x := 1461 * d) (by omega), u32 (x := e) (by omega),
    u32 (x := 5 * e + 2) (by omega), u32 (x := 153 * m + 2) (by omega),
    u32 (x := 100 * b + d - 4800 + m / 10) (by omega),
    u32 (x := m + 3 - 12 * (m / 10)) (by omega),
    u32 (x := e - (153 * m + 2) / 5 + 1) (by omega),
    u16 outYear, u16 outMonth, u16 outDay]
  rfl

theorem neriEncodeRefines {date : CivilDate} (valid : date.Valid)
    (range : NeriSchneider.DateRange date) :
    NeriSchneider.encodeCpp? date = some (NeriSchneider.encode date) := by
  have monthLo := valid.1
  have monthHi := valid.2.1
  have dayLo := valid.2.2.1
  have yearLo := range.1
  have yearHi := range.2
  have dayHi := day_le_31 valid
  let j : Int := if date.month ≤ 2 then 1 else 0
  let y := date.year + NeriSchneider.yearShift - j
  let m := (date.month : Int) + 12 * j
  let d := (date.day : Int) - 1
  let c := y / 100
  let yearDays := 1461 * y / 4 - c + c / 4
  have yFit : 0 ≤ y ∧ y ≤ 2939744 := by
    change -32800 ≤ date.year - j at yearLo
    change date.year - j ≤ 2906944 at yearHi
    dsimp [y, NeriSchneider.yearShift]
    omega
  have mFit : 3 ≤ m ∧ m ≤ 14 := by dsimp [m, j]; split <;> omega
  have dFit : 0 ≤ d ∧ d ≤ 30 := by dsimp [d]; omega
  have yearDaysFit : 0 ≤ yearDays ∧ yearDays < 4294967296 := by
    dsimp [yearDays, c]
    omega
  have resultFit : -2147483648 ≤ NeriSchneider.encode date ∧ NeriSchneider.encode date < 2147483648 := by
    obtain ⟨lo, hi⟩ := (neriRange valid).mp range
    omega
  unfold NeriSchneider.encodeCpp?
  rw [ite_eq_left ⟨valid, range⟩]
  dsimp only
  rw [u32 (x := y) (by omega), u32 (x := 1461 * y) (by omega),
    u32 (x := yearDays) yearDaysFit, u32 (x := m) (by omega),
    u32 (x := 979 * m - 2919) (by omega), u32 (x := d) (by omega)]
  have result : yearDays + (979 * m - 2919) / 32 + d - NeriSchneider.dayShift =
      NeriSchneider.encode date := by
    change yearDays + (979 * m - 2919) / 32 + (↑date.day - 1) - NeriSchneider.dayShift =
      yearDays + (979 * m - 2919) / 32 + ↑date.day - 1 - NeriSchneider.dayShift
    omega
  rw [result, signed32_eq resultFit]

private theorem reciprocalYear {n : Int} (bounds : 0 ≤ n ∧ n ≤ 146099) :
    let p := 2939745 * n
    p / 4294967296 = n / 1461 ∧ unsigned 32 p / 2939745 = n % 1461 := by
  let q := n / 1461
  let r := n % 1461
  -- 2939745 * 1461 = 2^32 + 149. The excess stays below one reciprocal unit.
  let tail := 2939745 * r + 149 * q
  have qFit : 0 ≤ q ∧ q ≤ 99 := by dsimp [q]; omega
  have rFit : 0 ≤ r ∧ r ≤ 1460 := by dsimp [r]; omega
  have splitProduct : 2939745 * n = 4294967296 * q + tail := by dsimp [tail, q, r]; omega
  have tailFit : 0 ≤ tail ∧ tail < 4294967296 := by dsimp [tail]; omega
  have high : (2939745 * n) / 4294967296 = q := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 4294967296)]
    omega
  refine ⟨high, ?_⟩
  change (2939745 * n) % 4294967296 / 2939745 = r
  rw [Int.emod_def, high, Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 2939745)]
  dsimp only [tail] at splitProduct
  omega

theorem neriDecodeRefines {day : Int} (range : NeriSchneider.DayRange day) :
    NeriSchneider.decodeCpp? day = some (NeriSchneider.decode day) := by
  have lo := range.1
  have hi := range.2
  let n := day + NeriSchneider.dayShift
  let n₁ := 4 * n + 3
  let c := n₁ / 146097
  let n₂ := 4 * (n₁ % 146097 / 4) + 3
  let yearDay := n₂ % 1461 / 4
  let n₃ := 2141 * yearDay + 197913
  let m := n₃ / 65536
  let d := n₃ % 65536 / 2141
  let j : Int := if yearDay ≥ 306 then 1 else 0
  have nFit : 0 ≤ n ∧ n ≤ 1073741823 := by dsimp [n, NeriSchneider.dayShift]; omega
  have n₁Fit : 0 ≤ n₁ ∧ n₁ < 4294967296 := by dsimp [n₁]; omega
  have cFit : 0 ≤ c ∧ c ≤ 29400 := by dsimp [c]; omega
  have n₂Fit : 0 ≤ n₂ ∧ n₂ ≤ 146099 := by dsimp [n₂]; omega
  have yearDayFit : 0 ≤ yearDay ∧ yearDay ≤ 365 := by dsimp [yearDay]; omega
  have n₃Fit : 0 ≤ n₃ ∧ n₃ < 1000000 := by dsimp [n₃]; omega
  have outMonth : 0 ≤ m - 12 * j ∧ m - 12 * j < 4294967296 := by dsimp [m, j, n₃]; split <;> omega
  have outDay : 0 ≤ d + 1 ∧ d + 1 < 4294967296 := by dsimp [d]; omega
  have outYear : -2147483648 ≤ 100 * c + n₂ / 1461 - NeriSchneider.yearShift + j ∧
      100 * c + n₂ / 1461 - NeriSchneider.yearShift + j < 2147483648 := by
    dsimp [j, NeriSchneider.yearShift]
    split <;> omega
  obtain ⟨high, low⟩ := reciprocalYear n₂Fit
  unfold NeriSchneider.decodeCpp?
  rw [ite_eq_left range]
  dsimp only
  rw [u32 (x := n) (by omega), u32 (x := n₁) n₁Fit, u32 (x := n₂) (by omega),
    u64 (x := 2939745 * n₂) (by omega), high, low, u32 (x := n₃) (by omega),
    signed32_eq outYear, u32 outMonth, u32 outDay]
  rfl

theorem llvmPackedMonthDay (year shift yearPart : Int) :
    LLVM.packedMonthDay year shift yearPart =
      LLVM.packedMonthDayLowBits year shift yearPart -
        (if year < 0 ∧ year % 4 ≠ 0 then 2048 else 0) := by
  simp only [LLVM.packedMonthDay, LLVM.packedMonthDayLowBits, Int.tmod_eq_emod,
    Int.dvd_iff_emod_eq_zero]
  split <;> split <;> omega

end Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences

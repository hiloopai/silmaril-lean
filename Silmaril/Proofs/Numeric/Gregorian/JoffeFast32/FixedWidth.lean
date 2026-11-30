module

public import Silmaril.Numeric.Gregorian.JoffeFast32.Defs
import Silmaril.Proofs.Numeric.Gregorian.JoffeFast32.Backwards
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms

/-! Word arithmetic refinement for the pinned Joffe v1 headers. -/

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeFast32

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeFast32
open Silmaril.Numeric.Gregorian.JoffeFast32.Internal

private theorem u32_eq {x : Int} (h : 0 ≤ x ∧ x < 4294967296) : u32 x = x :=
  Int.emod_eq_of_lt h.1 h.2

private theorem u64_eq {x : Int} (h : 0 ≤ x ∧ x < 18446744073709551616) : u64 x = x :=
  Int.emod_eq_of_lt h.1 h.2

private theorem s32_eq {x : Int} (h : Int32Range x) : s32 x = x := by
  obtain ⟨lo, hi⟩ := h
  unfold s32
  rw [u32_eq (x := x + 2147483648) (by omega)]
  omega

private theorem s32_sub_add (base years bump : Int) :
    s32 (u32 (base - years) + bump) = s32 (base - years + bump) := by
  simp only [s32, u32, Int.add_assoc, Int.emod_add_emod]

/-- The round-down reciprocal undershoots by one at positive era boundaries.
    The century correction cancels precisely that difference. -/
private theorem centuryPadding (rev : Int) (h : 0 ≤ rev ∧ rev ≤ 1073719813) :
    let c := rev * 3853261555 / 140737488355328
    let exactCentury := 4 * rev / 146097
    c - c / 4 = exactCentury - exactCentury / 4 := by
  let c := rev * 3853261555 / 140737488355328
  let q := 4 * rev / 146097
  let r := (4 * rev) % 146097
  change c - c / 4 = q - q / 4
  have qc : 4 * rev = q * 146097 + r := by dsimp [q, r]; omega
  have hc : c = rev * 3853261555 / 140737488355328 := rfl
  have hr : 0 ≤ r ∧ r < 146097 := by dsimp [r]; omega
  have product :
      146097 * (rev * 3853261555 - 140737488355328 * q) =
        140737488355328 * r - 20477 * rev := by omega
  by_cases zero : rev = 0
  · subst rev
    decide
  by_cases residual : r = 0
  · have previous : c = q - 1 := by omega
    have qMod : q % 4 = 0 := by
      have scaled : 4 * rev = q + (36524 * q) * 4 := by omega
      have mod4 := congrArg (fun x : Int => x % 4) scaled
      simp at mod4
      exact mod4.symm
    rw [previous]
    omega
  · have same : c = q := by omega
    rw [same]

/-- The round-up reciprocal gives the exact year quotient on the whole window. -/
private theorem yearQuotient (julian : Int) (h : 0 ≤ julian ∧ julian ≤ 1073741861) :
    julian * 3010298776 / 1099511627776 = 4 * julian / 1461 := by
  let q := 4 * julian / 1461
  let r := (4 * julian) % 1461
  change julian * 3010298776 / 1099511627776 = q
  have qr : 4 * julian = 1461 * q + r := by dsimp [q, r]; omega
  have norms : 0 ≤ r ∧ r < 1461 := by dsimp [r]; omega
  have product :
      1461 * (julian * 3010298776 - 1099511627776 * q) =
        1099511627776 * r + 632 * julian := by omega
  omega

private theorem backwardsRefines (branch : Branch) (era rev : Int)
    (hr : 0 ≤ rev ∧ rev ≤ 1073719813)
    (eraBounds : -20000 ≤ era ∧ era ≤ 20000) :
    decodeBackwards branch (400 * era - 1) rev =
      CivilDate.ofEpochDay (146097 * era - 719469 - rev) := by
  let c := rev * 3853261555 / 140737488355328
  let j := rev + 4 * rev / 146097 - (4 * rev / 146097) / 4
  let y := 4 * j / 1461
  let rem := j - y * 1461 / 4
  let fields := monthDay branch rem
  have hc : c = rev * 3853261555 / 140737488355328 := rfl
  have hj : j = rev + 4 * rev / 146097 - (4 * rev / 146097) / 4 := rfl
  have hy : y = 4 * j / 1461 := rfl
  have cBound : 0 ≤ c ∧ c ≤ 29397 := by omega
  have jBound : 0 ≤ j ∧ j ≤ 1073741861 := by omega
  have yBound : 0 ≤ y ∧ y ≤ 2939744 := by omega
  have remBound : 0 ≤ rem ∧ rem ≤ 365 := by dsimp [rem]; omega
  have julianEq : rev + c - c / 4 = j := by
    have padding : c - c / 4 = 4 * rev / 146097 - (4 * rev / 146097) / 4 :=
      centuryPadding rev hr
    omega
  have bump : 0 ≤ fields.bump ∧ fields.bump ≤ 1 := by
    cases branch <;> simp [fields, monthDay] <;> split <;> omega
  unfold decodeBackwards
  dsimp only
  rw [u64_eq (x := rev * 3853261555) (by omega)]
  change (⟨s32 (u32 (400 * era - 1 -
      u32 (u64 (u32 (u32 (rev + u32 c) - u32 c / 4) * 3010298776) / 1099511627776)) + _),
      _, _⟩ : CivilDate) = _
  rw [u32_eq (x := c) (by omega), u32_eq (x := rev + c) (by omega), julianEq,
    u32_eq (x := j) (by omega), u64_eq (x := j * 3010298776) (by omega), yearQuotient j jBound]
  change (⟨s32 (u32 (400 * era - 1 - u32 y) + _), _, _⟩ : CivilDate) = _
  rw [u32_eq (x := y) (by omega), u32_eq (x := y * 1461) (by omega),
    u32_eq (x := rem) (by omega)]
  change (⟨s32 (u32 (400 * era - 1 - y) + fields.bump), fields.month, fields.day⟩ :
    CivilDate) = _
  rw [s32_sub_add, s32_eq (x := 400 * era - 1 - y + fields.bump) ⟨by omega, by omega⟩]
  exact backwardsCalendar branch era rev

private theorem backwardsYearWord (branch : Branch) (yearShift rev : Int) :
    decodeBackwards branch (u32 yearShift) rev = decodeBackwards branch yearShift rev := by
  unfold decodeBackwards
  simp only [u32, Int.emod_sub_emod]

public theorem narrowExact (branch : Branch) (day : Int) (h : NarrowRange day) :
    decodeNarrow branch day = CivilDate.ofEpochDay day := by
  obtain ⟨lo, hi⟩ := h
  unfold decodeNarrow
  rw [u32_eq (x := 11260485 - day) (by omega)]
  have exactDay := backwardsRefines branch 82 (11260485 - day) ⟨by omega, by omega⟩ (by decide)
  change decodeBackwards branch 32799 (11260485 - day) =
    CivilDate.ofEpochDay (11260485 - (11260485 - day)) at exactDay
  rwa [show 11260485 - (11260485 - day) = day by omega] at exactDay

public theorem wideExact (branch : Branch) (day : Int) (h : Int32Range day) :
    decodeWide branch day = CivilDate.ofEpochDay day := by
  obtain ⟨lo, hi⟩ := h
  unfold decodeWide Internal.decodeBucketed
  dsimp only
  rw [u32_eq (x := day + 2147483648) (by omega)]
  let d0 := day + 2147483648
  let bucket := d0 / 131072
  let rev := bucket * 146097 - d0 + 160958
  have hd0 : d0 = day + 2147483648 := rfl
  have hb : bucket = d0 / 131072 := rfl
  have bucketBounds : 0 ≤ bucket ∧ bucket ≤ 32767 := by omega
  have revDef : rev = bucket * 146097 - d0 + 160958 := rfl
  have decompose : d0 = bucket * 131072 + d0 % 131072 := by omega
  have revBounds : 29887 ≤ rev ∧ rev ≤ 492485133 := by omega
  change decodeBackwards branch (u32 (u32 (bucket * 400) - 5877201))
    (u32 (u32 (u32 (bucket * 146097) - d0) + 160958)) = _
  have reverseWord : u32 (u32 (u32 (bucket * 146097) - d0) + 160958) = u32 rev := by
    simp only [u32, Int.emod_add_emod, Int.emod_sub_emod, rev]
  have yearWord : u32 (u32 (bucket * 400) - 5877201) = u32 (400 * (bucket - 14693) - 1) := by
    simp only [u32, Int.emod_sub_emod]
    congr 1
    omega
  rw [reverseWord, u32_eq (x := rev) (by omega), yearWord, backwardsYearWord,
    backwardsRefines _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  congr 1
  omega

private theorem monthNumerator (month : Nat) (lo : 1 ≤ month) (hi : month ≤ 12) :
    let numerator := 979 * (month : Int) + (if month ≤ 2 then 8829 else -2919)
    let marchMonth := (month : Int) + (if month ≤ 2 then 9 else -3)
    (0 ≤ numerator ∧ numerator < 4294967296) ∧ numerator / 32 = (153 * marchMonth + 2) / 5 := by
  have months : month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨
      month = 7 ∨ month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 ∨ month = 12 := by omega
  rcases months with h | h | h | h | h | h | h | h | h | h | h | h <;> subst month <;> decide

/-- The common inverse recovers every representable civil epoch day. The
    unsigned accumulation may cross 2^32 before subtracting the epoch bias. -/
public theorem encodeExact {date : CivilDate} {day : Int}
    (encoded : date.toEpochDay? = some day) (range : Int32Range day) :
    encodeCpp? date = some day := by
  obtain ⟨valid, march⟩ := CivilDate.toEpochDay?_eq_some_iff_march.mp encoded
  have canonical := CivilDate.ofEpochDay_toEpochDay? encoded
  have marchEra := CivilDate.ofEpochDay_march_era day
  rw [canonical] at marchEra
  obtain ⟨lo, hi⟩ := range
  let bump : Int := if date.month ≤ 2 then 1 else 0
  let y := date.year - bump
  let era := y / 400
  let yoe := y % 400
  let years := date.year + 5880000 - bump
  change era = (day + 719468) / 146097 at marchEra
  have yEq : y = date.year - bump := rfl
  have ySplit : y = 400 * era + yoe := by dsimp [era, yoe]; omega
  have yoeBounds : 0 ≤ yoe ∧ yoe < 400 := by dsimp [yoe]; omega
  have bumpBounds : 0 ≤ bump ∧ bump ≤ 1 := by dsimp [bump]; split <;> decide
  have dateYear : -5880000 < date.year ∧ date.year ≤ 5882000 := by omega
  have shifted : years = 400 * (era + 14700) + yoe := by dsimp [years]; omega
  have q4 : years / 4 = 100 * (era + 14700) + yoe / 4 := by omega
  have q100 : years / 100 = 4 * (era + 14700) + yoe / 100 := by omega
  have q400 : (years / 100) / 4 = era + 14700 := by omega
  have phase : (if bump = 1 then (8829 : Int) else -2919) =
      if date.month ≤ 2 then 8829 else -2919 := by dsimp [bump]; split <;> decide
  obtain ⟨numFit, numExact⟩ := monthNumerator date.month valid.1 valid.2.1
  let monthDays := (153 * ((date.month : Int) + (if date.month ≤ 2 then 9 else -3)) + 2) / 5
  let yearDays := u32 (u32 (u32 (u32 (years * 365) + years / 4) - years / 100) + (years / 100) / 4)
  unfold encodeCpp?
  rw [ite_eq_left ⟨valid, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩]
  dsimp only
  rw [u32_eq (x := date.year + 5880000) (by omega)]
  change some (s32 (u32 (u32 (u32 (_ + u32 (979 * s32 date.month +
    (if bump = 1 then 8829 else -2919)) / 32) + date.day) - 2148345369))) = some day
  have mlo := valid.1
  have mhi := valid.2.1
  rw [u32_eq (x := years) (by dsimp [years]; omega),
    s32_eq (x := date.month) ⟨by omega, by omega⟩, phase, u32_eq numFit, numExact]
  change some (s32 (u32 (u32 (u32 (yearDays + monthDays) + date.day) - 2148345369))) =
    some day
  have word : u32 (u32 (u32 (yearDays + monthDays) + date.day) - 2148345369) =
      u32 (years * 365 + years / 4 - years / 100 + (years / 100) / 4 +
        monthDays + date.day - 2148345369) := by
    simp only [yearDays, u32, Int.emod_add_emod, Int.emod_sub_emod]
  have formula : years * 365 + years / 4 - years / 100 + (years / 100) / 4 +
      monthDays + date.day - 2148345369 = day := by
    change day = era * 146097 + 365 * yoe + yoe / 4 - yoe / 100 +
      monthDays + date.day - 1 - 719468 at march
    omega
  rw [word, formula]
  have normalize : s32 (u32 day) = s32 day := by
    simp only [s32, u32, Int.emod_add_emod]
  rw [normalize, s32_eq ⟨lo, hi⟩]

end Silmaril.Proofs.Numeric.Gregorian.JoffeFast32

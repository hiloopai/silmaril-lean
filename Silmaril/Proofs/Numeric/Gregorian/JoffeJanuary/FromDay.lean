module

public import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms
import Silmaril.Numeric.Gregorian.ISODate.Thms
import Init.Data.SInt.Lemmas

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeJanuary

-- January 1 in an era starting at year 0, with the century corrections counted
-- before the current year.
private theorem januaryStart (year : Int) :
    yearStart year + 719528 =
      (1461 * year + 3) / 4 - (year + 99) / 100 + (year + 399) / 400 := by
  dsimp only [yearStart]
  rw [show 1461 * year + 3 = (year - 1) + (365 * year + 1) * 4 by omega,
    show year + 99 = (year - 1) + 1 * 100 by omega,
    show year + 399 = (year - 1) + 1 * 400 by omega]
  rw [Int.add_mul_ediv_right _ _ (by decide), Int.add_mul_ediv_right _ _ (by decide),
    Int.add_mul_ediv_right _ _ (by decide)]
  omega

private def century (r : Int) : Int :=
  if r < 36525 then 0 else if r < 73049 then 1 else if r < 109573 then 2 else 3

/-- The three short first years of centuries inside a Gregorian cycle. -/
private def shortYear (r : Int) : Prop :=
  (36525 ≤ r ∧ r < 36890) ∨ (73049 ≤ r ∧ r < 73414) ∨ (109573 ≤ r ∧ r < 109938)

private instance (r : Int) : Decidable (shortYear r) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem yearPhase {r : Int} (hr : 0 ≤ r ∧ r < 146097) :
    let z := OrdinalDate.ofEpochDay (r - 719528)
    0 ≤ z.year ∧ z.year < 400 ∧
      r + century r = (1461 * z.year + 3) / 4 + (z.ordinal : Int) - 1 +
        (if shortYear r then 1 else 0) ∧
      (isLeapYear z.year = true ↔ z.year % 4 = 0 ∧ ¬ shortYear r) ∧
      (shortYear r → z.year % 4 = 0) := by
  dsimp only
  let z := OrdinalDate.ofEpochDay (r - 719528)
  have h := OrdinalDate.toEpochDay_ofEpochDay (r - 719528)
  change z.toEpochDay? = some _ at h
  have valid : z.Valid := by
    by_contra no
    simp [OrdinalDate.toEpochDay?, no] at h
  have start : r - 719528 = yearStart z.year + z.ordinal - 1 := by
    simpa [OrdinalDate.toEpochDay?, valid, eq_comm] using h
  change 0 ≤ z.year ∧ z.year < 400 ∧
    r + century r = (1461 * z.year + 3) / 4 + (z.ordinal : Int) - 1 +
      (if shortYear r then 1 else 0) ∧
    (isLeapYear z.year = true ↔ z.year % 4 = 0 ∧ ¬ shortYear r) ∧
    (shortYear r → z.year % 4 = 0)
  have next : r < yearStart (z.year + 1) + 719528 := by
    rw [yearStart_succ]
    have := valid.2
    change z.ordinal ≤ daysInYear z.year at this
    omega
  have first : 1 ≤ z.ordinal := valid.1
  have mono : StrictMono yearStart := strictMono_int_of_lt_succ fun y => by
    rw [yearStart_succ]
    cases h : isLeapYear y <;> simp [daysInYear, h] <;> omega
  have before (y d : Int) (anchor : yearStart y + 719528 = d) :
      r < d ↔ z.year < y := by
    constructor
    · intro bound
      by_cases yes : z.year < y
      · exact yes
      have := mono.monotone (show y ≤ z.year by omega)
      omega
    · intro bound
      have := mono.monotone (show z.year + 1 ≤ y by omega)
      omega
  have b0 := before 0 0 (by decide)
  have b1 := before 100 36525 (by decide)
  have b2 := before 200 73049 (by decide)
  have b3 := before 300 109573 (by decide)
  have b4 := before 400 146097 (by decide)
  have b1' := before 101 36890 (by decide)
  have b2' := before 201 73414 (by decide)
  have b3' := before 301 109938 (by decide)
  have yearBounds : 0 ≤ z.year ∧ z.year < 400 := by omega
  have hc : century r = z.year / 100 := by
    unfold century
    repeat' split
    all_goals omega
  have hs : shortYear r ↔ (z.year = 100 ∨ z.year = 200 ∨ z.year = 300) := by
    unfold shortYear
    omega
  refine ⟨yearBounds.1, yearBounds.2, ?_, ?_, ?_⟩
  · have := januaryStart z.year
    rw [hc]
    simp only [hs]
    split <;> omega
  · rw [isLeapYear_iff]
    simp only [Int.dvd_iff_emod_eq_zero, hs]
    omega
  · rw [hs]
    omega

private theorem isoShift (r e : Int) :
    OrdinalDate.ofEpochDay (r - 719528 + 146097 * e) =
      { OrdinalDate.ofEpochDay (r - 719528) with
        year := (OrdinalDate.ofEpochDay (r - 719528)).year + 400 * e } := by
  simp only [OrdinalDate.ofEpochDay, CivilDate.ofEpochDay_shift400, yearStart_shift]
  congr 1
  omega

-- The floor reciprocal misses an exact 400-year boundary by one century.
-- At that boundary the missing century increment and /4 decrement cancel.
private theorem centuryParts32 {x : Int} (range : 366 ≤ x ∧ x ≤ 1739698603) :
    let e := x / 146097
    let r := x % 146097
    let cn := x * 3853261555 / 32768
    let c := cn / 4294967296
    x - c / 4 + c = 146100 * e + r + century r ∧
      (c % 4 = 0 ∨ cn % 4294967296 > 42920275 ↔ ¬ shortYear r) := by
  dsimp only
  let e := x / 146097
  let r := x % 146097
  let j := if r = 0 then -1 else century r
  let cn := x * 3853261555 / 32768
  have he : 0 ≤ e ∧ e ≤ 11907 := by dsimp [e]; omega
  have hr : 0 ≤ r ∧ r < 146097 := by dsimp [r]; omega
  have hx : x = 146097 * e + r := by dsimp [e, r]; omega
  have c : cn / 4294967296 = 4 * e + j := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 4294967296)]
    unfold j century
    dsimp only [cn]
    repeat' split
    all_goals omega
  change x - (cn / 4294967296) / 4 + cn / 4294967296 = _ ∧
    (cn / 4294967296 % 4 = 0 ∨ cn % 4294967296 > 42920275 ↔ ¬ shortYear r)
  rw [c]
  have cp : cn % 4294967296 = cn - 4294967296 * (4 * e + j) := by
    have := Int.emod_add_mul_ediv cn 4294967296
    omega
  rw [cp]
  unfold j century shortYear
  dsimp only [cn]
  repeat' split
  all_goals omega

private theorem centuryParts64 {x : Int} (range : 730482853235880 ≤ x ∧ x ≤ 730487148203175) :
    let e := x / 146097
    let r := x % 146097
    let cn := x * 505054698555331
    let c := cn / 18446744073709551616
    x - c / 4 + c = 146100 * e + r + century r ∧
      (c % 4 = 0 ∨ cn % 18446744073709551616 > 184341179655139940 ↔ ¬ shortYear r) := by
  dsimp only
  let e := x / 146097
  let r := x % 146097
  let j := if r = 0 then -1 else century r
  let cn := x * 505054698555331
  have he : 4999985305 ≤ e ∧ e ≤ 5000014703 := by dsimp [e]; omega
  have hr : 0 ≤ r ∧ r < 146097 := by dsimp [r]; omega
  have hx : x = 146097 * e + r := by dsimp [e, r]; omega
  have c : cn / 18446744073709551616 = 4 * e + j := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 18446744073709551616)]
    unfold j century
    dsimp only [cn]
    repeat' split
    all_goals omega
  change x - (cn / 18446744073709551616) / 4 + cn / 18446744073709551616 = _ ∧
    (cn / 18446744073709551616 % 4 = 0 ∨ cn % 18446744073709551616 > 184341179655139940 ↔
      ¬ shortYear r)
  rw [c]
  have cp : cn % 18446744073709551616 = cn - 18446744073709551616 * (4 * e + j) := by
    have := Int.emod_add_mul_ediv cn 18446744073709551616
    omega
  rw [cp]
  unfold j century shortYear
  dsimp only [cn]
  repeat' split
  all_goals omega

private theorem julianPhase {r e : Int} (range : 0 ≤ r ∧ r < 146097) :
    let z := OrdinalDate.ofEpochDay (r - 719528)
    let jul := 146100 * e + r + century r
    let y := 400 * e + z.year
    let f := 4 * jul - 1461 * y
    (0 ≤ f ∧ f < 1461) ∧
      f / 4 + (if ¬ shortYear r then 1 else 0) = (z.ordinal : Int) := by
  obtain ⟨_, _, phase, leap, centuryFour⟩ := yearPhase range
  let z := OrdinalDate.ofEpochDay (r - 719528)
  change r + century r = (1461 * z.year + 3) / 4 + (z.ordinal : Int) - 1 +
    (if shortYear r then 1 else 0) at phase
  change (isLeapYear z.year = true ↔ z.year % 4 = 0 ∧ ¬ shortYear r) at leap
  change shortYear r → z.year % 4 = 0 at centuryFour
  have enc := OrdinalDate.toEpochDay_ofEpochDay (r - 719528)
  change z.toEpochDay? = some _ at enc
  have valid : z.Valid := by
    by_contra no
    simp [OrdinalDate.toEpochDay?, no] at enc
  have first := valid.1
  have last := valid.2
  change 1 ≤ z.ordinal at first
  change z.ordinal ≤ (if isLeapYear z.year then 366 else 365) at last
  let f := 4 * (146100 * e + r + century r) - 1461 * (400 * e + z.year)
  change (0 ≤ f ∧ f < 1461) ∧ f / 4 + (if ¬ shortYear r then 1 else 0) = (z.ordinal : Int)
  have residual : f = 4 * ((z.ordinal : Int) - 1 + (if shortYear r then 1 else 0)) +
      (4 * ((1461 * z.year + 3) / 4) - 1461 * z.year) := by dsimp [f]; omega
  by_cases short : shortYear r
  · have common : isLeapYear z.year ≠ true := fun h => (leap.mp h).2 short
    have four := centuryFour short
    simp only [ite_eq_left short, ite_eq_right (not_not.mpr short), ite_eq_right common] at *
    rw [residual]
    have exactDiv : 4 * ((1461 * z.year + 3) / 4) - 1461 * z.year = 0 := by
      have align : 1461 * z.year + 3 = 3 + (1461 * (z.year / 4)) * 4 := by omega
      rw [align, Int.add_mul_ediv_right _ _ (by decide)]
      omega
    rw [exactDiv]
    omega
  · simp only [ite_eq_right short, ite_eq_left short] at residual ⊢
    by_cases isLeap : isLeapYear z.year = true
    · have four := (leap.mp isLeap).1
      simp only [ite_eq_left isLeap] at last
      have exactDiv : 4 * ((1461 * z.year + 3) / 4) - 1461 * z.year = 0 := by
        have align : 1461 * z.year + 3 = 3 + (1461 * (z.year / 4)) * 4 := by omega
        rw [align, Int.add_mul_ediv_right _ _ (by decide)]
        omega
      rw [residual, exactDiv]
      omega
    · simp only [ite_eq_right isLeap] at last
      rw [residual]
      omega

-- The additional slack required by the eight discarded product bits is
-- available above jul = 589. Below that point the quarter-day residue is 3.
-- At the high end only three Julian years are in the error band.
private theorem yearParts32 {jul y : Int} (range : 366 ≤ jul ∧ jul ≤ 1739734327)
    (phase : 0 ≤ 4 * jul - 1461 * y ∧ 4 * jul - 1461 * y < 1461) :
    let yn := jul * 3010298776 / 256
    yn / 4294967296 = y ∧ (yn % 4294967296 * 1461) / 17179869184 =
      (4 * jul - 1461 * y) / 4 := by
  dsimp only
  let f := 4 * jul - 1461 * y
  let n := f / 4
  let p := jul * 3010298776
  let yn := p / 256
  have phase' : 0 ≤ f ∧ f < 1461 := phase
  have residue : 1461 * (p - 1099511627776 * y) = 1099511627776 * f + 632 * jul := by
    dsimp [p, f]
    omega
  have bottom : 4398046511104 * n + 372555 ≤ 1099511627776 * f + 632 * jul := by
    by_cases safe : 590 ≤ jul
    · have := Int.emod_add_mul_ediv f 4
      omega
    · have lone : y = 1 := by dsimp [f] at phase'; omega
      have phase3 : f % 4 = 3 := by dsimp [f]; rw [lone]; omega
      have := Int.emod_add_mul_ediv f 4
      omega
  have top : 1099511627776 * f + 632 * jul < 4398046511104 * (n + 1) ∧
      1099511627776 * f + 632 * jul < 1606386488180736 := by
    by_cases safe : jul ≤ 1739733588
    · have := Int.emod_add_mul_ediv f 4
      omega
    · have years : y = 4763130 ∨ y = 4763131 ∨ y = 4763132 := by
        dsimp [f] at phase'
        omega
      have phase2 : f % 4 ≤ 2 ∧ f < 1460 := by
        have expression : f = 4 * jul - 1461 * y := rfl
        rcases years with h | h | h <;> rw [h] at expression <;> omega
      have := Int.emod_add_mul_ediv f 4
      omega
  have yearEq : yn / 4294967296 = y := by
    unfold yn
    rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 256)]
    change p / 1099511627776 = y
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 1099511627776)]
    omega
  change yn / 4294967296 = y ∧ _ = n
  refine ⟨yearEq, ?_⟩
  have lo : yn % 4294967296 = yn - 4294967296 * y := by
    have := Int.emod_add_mul_ediv yn 4294967296
    omega
  have trunc : 0 ≤ p - 256 * yn ∧ p - 256 * yn ≤ 255 := by
    dsimp [yn]
    omega
  rw [lo, Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 17179869184)]
  omega

private theorem yearParts64 {jul y : Int} (range : 0 ≤ jul ∧ jul ≤ 730502148247287)
    (phase : 0 ≤ 4 * jul - 1461 * y ∧ 4 * jul - 1461 * y < 1461) :
    let yn := jul * 50504432782230121
    yn / 18446744073709551616 = y ∧ (yn % 18446744073709551616 * 1461) /
      73786976294838206464 = (4 * jul - 1461 * y) / 4 := by
  dsimp only
  let f := 4 * jul - 1461 * y
  let n := f / 4
  let p := jul * 50504432782230121
  have phase' : 0 ≤ f ∧ f < 1461 := phase
  have residue : 1461 * (p - 18446744073709551616 * y) = 18446744073709551616 * f + 317 * jul := by
    dsimp [p, f]
    omega
  have yearEq : p / 18446744073709551616 = y := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 18446744073709551616)]
    omega
  change p / 18446744073709551616 = y ∧ _ = n
  refine ⟨yearEq, ?_⟩
  have lo : p % 18446744073709551616 = p - 18446744073709551616 * y := by
    have := Int.emod_add_mul_ediv p 18446744073709551616
    omega
  have frac : 0 ≤ f - 4 * n ∧ f - 4 * n < 4 := by dsimp [n]; omega
  rw [lo, Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 73786976294838206464)]
  omega

private theorem decode_eq (day eras radix cm cs cut ym ys : Int)
    (parts :
      let x := day + 146097 * eras + 719528
      let e := x / 146097
      let r := x % 146097
      let cn := x * cm / cs
      let c := cn / radix
      x - c / 4 + c = 146100 * e + r + century r ∧
        (c % 4 = 0 ∨ cn % radix > cut ↔ ¬ shortYear r))
    (erabounds : -1000000 ≤ (day + 146097 * eras + 719528) / 146097 - eras ∧
      (day + 146097 * eras + 719528) / 146097 - eras ≤ 1000000)
    (yearParts :
      let x := day + 146097 * eras + 719528
      let e := x / 146097
      let r := x % 146097
      let jul := 146100 * e + r + century r
      ∀ y, (0 ≤ 4 * jul - 1461 * y ∧ 4 * jul - 1461 * y < 1461) →
        let yn := jul * ym / ys
        yn / radix = y ∧ yn % radix * 1461 / (4 * radix) = (4 * jul - 1461 * y) / 4) :
    Silmaril.Numeric.Gregorian.JoffeJanuary.Internal.decode false day eras radix cm cs cut ym ys =
      ordinalWithLeap day := by
  let x := day + 146097 * eras + 719528
  let e := x / 146097
  let r := x % 146097
  let z := OrdinalDate.ofEpochDay (r - 719528)
  let y := 400 * e + z.year
  let jul := 146100 * e + r + century r
  have hr : 0 ≤ r ∧ r < 146097 := by dsimp [r]; omega
  obtain ⟨ylo, yhi, _, leap, _⟩ := yearPhase hr
  change 0 ≤ z.year at ylo
  change z.year < 400 at yhi
  have br := julianPhase (e := e) hr
  have recovered := yearParts y br.1
  change jul * ym / ys / radix = y ∧
    jul * ym / ys % radix * 1461 / (4 * radix) = (4 * jul - 1461 * y) / 4 at recovered
  have dayShift : day = r - 719528 + 146097 * (e - eras) := by
    dsimp [e, r, x]
    omega
  have ordShift : OrdinalDate.ofEpochDay day = ⟨y - 400 * eras, z.ordinal⟩ := by
    rw [dayShift, isoShift]
    change (⟨z.year + 400 * (e - eras), z.ordinal⟩ : OrdinalDate) = ⟨y - 400 * eras, z.ordinal⟩
    rw [show z.year + 400 * (e - eras) = y - 400 * eras by dsimp only [y]; omega]
  have fit : -2 ^ 31 ≤ y - 400 * eras ∧ y - 400 * eras < 2 ^ 31 := by
    change -1000000 ≤ e - eras ∧ e - eras ≤ 1000000 at erabounds
    dsimp [y]
    omega
  have leapShift : isLeapYear (y - 400 * eras) = isLeapYear z.year := by
    rw [Bool.eq_iff_iff]
    simp only [isLeapYear_iff, Int.dvd_iff_emod_eq_zero]
    dsimp [y]
    omega
  have leapY : decide (y % 4 = 0 ∧ ¬ shortYear r) = isLeapYear z.year := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    change isLeapYear z.year = true ↔ z.year % 4 = 0 ∧ ¬ shortYear r at leap
    rw [leap, show y % 4 = z.year % 4 by dsimp only [y]; omega]
  have ordinal : ((4 * jul - 1461 * y) / 4 + (if ¬ shortYear r then 1 else 0)).toNat =
      z.ordinal := by rw [br.2, Int.toNat_natCast]
  simp only [Silmaril.Numeric.Gregorian.JoffeJanuary.Internal.decode, Bool.false_eq_true, ite_false,
    ordinalWithLeap]
  rw [parts.1, recovered.1, recovered.2]
  simp only [parts.2, Int32.toInt_ofInt_of_le fit.1 fit.2, ordShift, leapShift]
  change ((⟨y - 400 * eras, ((4 * jul - 1461 * y) / 4 + (if ¬ shortYear r then 1 else 0)).toNat⟩ : OrdinalDate),
    decide (y % 4 = 0 ∧ ¬ shortYear r)) = ((⟨y - 400 * eras, z.ordinal⟩ : OrdinalDate), isLeapYear z.year)
  rw [ordinal, leapY]

-- Narrowing the bias and Julian coordinate and widening each product preserve
-- the unbounded values on the advertised input interval.
private theorem decodeWord_eq (day eras radix cm cs cut ym ys : Int)
    (bias : let x := day + 146097 * eras + 719528; 0 ≤ x ∧ x < radix)
    (centuryProduct : let x := day + 146097 * eras + 719528; 0 ≤ x * cm ∧ x * cm < radix * radix)
    (julian : let x := day + 146097 * eras + 719528
      let c := x * cm / cs / radix
      let jul := x - c / 4 + c
      0 ≤ jul ∧ jul < radix ∧ 0 ≤ jul * ym ∧ jul * ym < radix * radix) :
    Silmaril.Numeric.Gregorian.JoffeJanuary.Internal.decode true day eras radix cm cs cut ym ys =
      Silmaril.Numeric.Gregorian.JoffeJanuary.Internal.decode false day eras radix cm cs cut ym ys := by
  simp only [Silmaril.Numeric.Gregorian.JoffeJanuary.Internal.decode, ite_true, Bool.false_eq_true, ite_false]
  rw [Int.emod_eq_of_lt bias.1 bias.2, Int.emod_eq_of_lt centuryProduct.1 centuryProduct.2,
    Int.emod_eq_of_lt julian.1 julian.2.1, Int.emod_eq_of_lt julian.2.2.1 julian.2.2.2]

theorem ordinalFast32_eq (day : Int32) (range : Fast32InRange day.toInt) :
    ordinalFast32 day = ordinalWithLeap day.toInt := by
  unfold ordinalFast32
  change -869850215 ≤ day.toInt ∧ day.toInt ≤ 869848022 at range
  have hx : 366 ≤ day.toInt + 146097 * 5949 + 719528 ∧
      day.toInt + 146097 * 5949 + 719528 ≤ 1739698603 := by omega
  let x := day.toInt + 146097 * 5949 + 719528
  let e := x / 146097
  let r := x % 146097
  let jul := 146100 * e + r + century r
  have hj : 366 ≤ jul ∧ jul ≤ 1739734327 := by
    have he : 0 ≤ e ∧ e ≤ 11907 := by dsimp only [e]; omega
    have hxr : x = 146097 * e + r := by dsimp only [e, r]; omega
    have bound : 0 ≤ century r ∧ century r ≤ 3 := by
      unfold century
      repeat' split
      all_goals omega
    change 366 ≤ x ∧ x ≤ 1739698603 at hx
    dsimp only [jul]
    omega
  have actualJul : x - (x * 3853261555 / 32768 / 4294967296) / 4 + x * 3853261555 / 32768 / 4294967296 = jul := by
    exact (centuryParts32 hx).1
  rw [decodeWord_eq day.toInt 5949 4294967296 3853261555 32768 42920275 3010298776 256
    (by change 0 ≤ x ∧ x < 4294967296; omega)
    (by change 0 ≤ x * 3853261555 ∧ x * 3853261555 < 4294967296 * 4294967296; omega)
    (by dsimp only; rw [actualJul]; omega)]
  apply decode_eq day.toInt 5949 4294967296 3853261555 32768 42920275 3010298776 256
    (centuryParts32 hx) (by omega)
  dsimp only
  exact fun _ phase => yearParts32 hj phase

theorem ordinalFast64_eq (day : Int32) : ordinalFast64 day = ordinalWithLeap day.toInt := by
  unfold ordinalFast64
  have lo := day.le_toInt
  have hi := day.toInt_lt
  change -2147483648 ≤ day.toInt at lo
  change day.toInt < 2147483648 at hi
  have hx : 730482853235880 ≤ day.toInt + 146097 * 5000000000 + 719528 ∧
      day.toInt + 146097 * 5000000000 + 719528 ≤ 730487148203175 := by omega
  have c : let x := day.toInt + 146097 * 5000000000 + 719528
    let cn := x * 505054698555331 / 1
    let centuryWord := cn / 18446744073709551616
    x - centuryWord / 4 + centuryWord = 146100 * (x / 146097) + x % 146097 + century (x % 146097) ∧
      (centuryWord % 4 = 0 ∨ cn % 18446744073709551616 > 184341179655139940 ↔
        ¬ shortYear (x % 146097)) := by simpa only [Int.ediv_one] using centuryParts64 hx
  let x := day.toInt + 146097 * 5000000000 + 719528
  let e := x / 146097
  let r := x % 146097
  let jul := 146100 * e + r + century r
  have hj : 0 ≤ jul ∧ jul ≤ 730502148247287 := by
    have he : 0 ≤ e ∧ e ≤ 5000014703 := by dsimp only [e]; omega
    have hxr : x = 146097 * e + r := by dsimp only [e, r]; omega
    have bound : 0 ≤ century r ∧ century r ≤ 3 := by
      unfold century
      repeat' split
      all_goals omega
    change 730482853235880 ≤ x ∧ x ≤ 730487148203175 at hx
    dsimp only [jul]
    omega
  have actualJul : x - (x * 505054698555331 / 1 / 18446744073709551616) / 4 + x * 505054698555331 / 1 / 18446744073709551616 = jul := by
    exact c.1
  rw [decodeWord_eq day.toInt 5000000000 18446744073709551616 505054698555331 1 184341179655139940 50504432782230121 1
    (by change 0 ≤ x ∧ x < 18446744073709551616; omega)
    (by change 0 ≤ x * 505054698555331 ∧ x * 505054698555331 < 18446744073709551616 * 18446744073709551616; omega)
    (by dsimp only; rw [actualJul]; omega)]
  apply decode_eq day.toInt 5000000000 18446744073709551616 505054698555331 1
    184341179655139940 50504432782230121 1 c (by omega)
  dsimp only
  intro y phase
  change jul * 50504432782230121 / 1 / 18446744073709551616 = y ∧
    (jul * 50504432782230121 / 1) % 18446744073709551616 * 1461 / 73786976294838206464 =
      (4 * jul - 1461 * y) / 4
  rw [Int.ediv_one]
  exact yearParts64 hj phase

end Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary

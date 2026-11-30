module

public import Silmaril.Numeric.Gregorian.Easter.Defs
import Silmaril.Proofs.Numeric.Gregorian.Easter.Computus

/-! Arithmetic refinement of the Fast Easter source profiles. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.Easter

open Silmaril.Numeric.Gregorian.Easter
open Silmaril.Numeric.Gregorian.Easter.Source

private theorem word32_eq {x : Int} (lo : 0 ≤ x) (hi : x < 4294967296) : word32 x = x :=
  Int.emod_eq_of_lt lo hi

private theorem word64_eq {x : Int} (lo : 0 ≤ x) (hi : x < 18446744073709551616) :
    word64 x = x :=
  Int.emod_eq_of_lt lo hi

private theorem signed32_eq {x : Int} (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    signed32 x = x := by
  unfold signed32
  rw [word32_eq (by omega) (by omega)]
  omega

private theorem correction (t a : Int) (lo : 0 ≤ t) :
    bit (t ≤ bit (10 < a)) = (if t = 0 ∨ (t = 1 ∧ 10 < a) then 1 else 0) := by
  unfold bit
  by_cases test : t = 0 ∨ (t = 1 ∧ 10 < a)
  · rw [ite_eq_left test, ite_eq_left]
    split <;> omega
  · rw [ite_eq_right test, ite_eq_right]
    split <;> omega

private def foldedPhase (y : Int) : Int :=
  11 * (y % 19) - (y / 100 - y / 400) + 8 * (y / 100) / 25

-- The bias preserves the Metonic residue and weekday. Its century increment
-- supplies the 13 in the canonical lunar equation and absorbs the constant 14.
private theorem fold (year : Int) :
    foldedPhase (year + 11103600) % 30 = epact year ∧
    (year + 11103600) % 19 = year % 19 ∧
    marchYear (year + 11103600) = marchYear year + 13796223 := by
  have metonic : (year + 11103600) % 19 = year % 19 := by omega
  refine ⟨?_, metonic, ?_⟩
  · unfold foldedPhase epact
    dsimp only
    rw [metonic]
    have solar : (year + 11103600) / 100 - (year + 11103600) / 400 =
        3 * (year / 100 + 1) / 4 + 83277 := by omega
    have lunar : 8 * ((year + 11103600) / 100) / 25 =
        (5 + 8 * (year / 100 + 1)) / 25 + 35531 := by omega
    rw [solar, lunar]
    omega
  · unfold marchYear
    omega

private theorem foldedMoon (year : Int) :
    let y := year + 11103600
    let t := foldedPhase y % 30
    28 - t - bit (t ≤ bit (10 < y % 19)) = fullMoonOffset year := by
  have ⟨phase, metonic, _⟩ := fold year
  dsimp only
  have nonneg : 0 ≤ epact year := by unfold epact; dsimp only; omega
  rw [phase, metonic, correction _ _ nonneg]
  rfl

private theorem foldedWeekday (year days : Int) :
    (marchYear (year + 11103600) + days) % 7 = (marchYear year + days) % 7 := by
  rw [(fold year).2.2]
  omega

private theorem readablePhase_eq (y : Int) (lo : 0 ≤ y) (hi : y ≤ 2158587247) :
    readablePhase y = foldedPhase y := by
  have h : 11 * (y % 19) - (y / 100 - (y / 100) / 4) + y / 100 * 8 / 25 =
      foldedPhase y := by rw [Int.mul_comm (y / 100) 8]; unfold foldedPhase; omega
  unfold readablePhase
  dsimp only
  rw [h, signed32_eq] <;> unfold foldedPhase <;> omega

-- A round-up reciprocal leaves an error of x * (divisor * multiplier - 2^32).
-- In each instance the error is below 2^32, so it cannot carry out of the
-- remainder after scaling: compare the product to adjacent high-word buckets.
private theorem century_high (y : Int) (lo : 0 ≤ y) (hi : y ≤ 27767435) :
    word64 (y * (2^32 / 100 + 1)) / 2^32 = y / 100 := by
  change word64 (y * 42949673) / 4294967296 = y / 100
  rw [word64_eq (by omega) (by omega), Int.ediv_eq_iff_of_pos (by decide)]
  omega

private theorem lunar_high (c : Int) (lo : 0 ≤ c) (hi : c ≤ 277674) :
    word64 (c * (2^32 * 8 / 25 + 1)) / 2^32 = 8 * c / 25 := by
  change word64 (c * 1374389535) / 4294967296 = 8 * c / 25
  rw [word64_eq (by omega) (by omega), Int.ediv_eq_iff_of_pos (by decide)]
  omega

private theorem epact_high (g : Int) (lo : 0 ≤ g) (hi : g ≤ 306783830)
    (safe : g ≤ 306783378 ∨ g % 30 ≠ 29) :
    word64 (g * (2^32 / 30 + 1)) / 2^32 = g / 30 := by
  change word64 (g * 143165577) / 4294967296 = g / 30
  rw [word64_eq (by omega) (by omega), Int.ediv_eq_iff_of_pos (by decide)]
  rcases safe with small | residue <;> omega

-- Split the product by 2^32 using 19 * 226050911 = 2^32 + 13.
private theorem metonic_words (y : Int) (lo : 0 ≤ y) (hi : y ≤ 27767435) :
    let b := word64 (y * (2^32 / 19 + 1 + 11 * 2^32))
    b / 2^32 = 11 * y + y / 19 ∧
      (0x90000000 < word32 b ↔ 10 < y % 19) := by
  change word64 (y * 47470691167) / 4294967296 = 11 * y + y / 19 ∧
    (2415919104 < word32 (word64 (y * 47470691167)) ↔ 10 < y % 19)
  rw [word64_eq (by omega) (by omega)]
  have high : y * 47470691167 / 4294967296 = 11 * y + y / 19 := by
    rw [Int.ediv_eq_iff_of_pos (by decide)]
    omega
  refine ⟨high, ?_⟩
  change 2415919104 < y * 47470691167 % 4294967296 ↔ 10 < y % 19
  have low := Int.emod_add_mul_ediv (y * 47470691167) 4294967296
  rw [high] at low
  omega

-- 30*q + r + 2*q = 32*q + r, with 0 ≤ r < 30.
private theorem padded_mod30 (x : Int) : (x + 2 * (x / 30)) % 32 = x % 30 := by
  have h : x + 2 * (x / 30) = x % 30 + x / 30 * 32 := by omega
  rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

-- The low word of 6/7-scaled x lies in bucket r when the positive drift is at
-- most 2^29. The residue r is taken in 1..7 so a Sunday advances one full week.
private theorem weekday_word (x bias phase : Int)
    (lo : 0 < 3 * x + 4294967296 * phase - 7 * bias)
    (hi : 3 * x + 4294967296 * phase - 7 * bias ≤
      536870912 * (7 - (x - phase) % 7)) :
    word32 (3681400539 * x + bias) / 536870912 = 7 - (x - phase) % 7 := by
  let r := 7 - (x - phase) % 7
  let drift := 3 * x + 4294967296 * phase - 7 * bias
  let low := (4294967296 * r - drift) / 7
  let q := (6 * x + phase - r) / 7
  have residue : 6 * x + phase = 7 * q + r := by unfold q r; omega
  have product : 3681400539 * x + bias = low + q * 4294967296 := by
    dsimp only [low, drift]
    omega
  have lowBounds : 0 ≤ low ∧ low < 4294967296 := by dsimp only [low, r]; omega
  change (3681400539 * x + bias) % 4294967296 / 536870912 = r
  rw [product, Int.add_mul_emod_self_right, Int.emod_eq_of_lt lowBounds.1 lowBounds.2]
  rw [Int.ediv_eq_iff_of_pos (by decide)]
  dsimp only [low, r]
  omega

-- Only the last two centuries reached by the reciprocal's error threshold
-- matter. The bad residue is impossible in the earlier century and forces a
-- multiple of 19 in the later one.
private theorem epact_window (y : Int) (hi : y ≤ 27767435)
    (exception : y ≠ 27767417) :
    let c := y / 100
    let g := 8 * c / 25 - (c - c / 4) + (11 * y + y / 19)
    g ≤ 306783830 ∧ (g ≤ 306783378 ∨ g % 30 ≠ 29) := by
  dsimp only
  constructor
  · omega
  · by_cases small : 8 * (y / 100) / 25 - (y / 100 - (y / 100) / 4) +
        (11 * y + y / 19) ≤ 306783378
    · exact Or.inl small
    · right
      have century : y / 100 = 277673 ∨ y / 100 = 277674 := by omega
      rcases century with early | late
      · rw [early]
        have metonic : (11 * y + y / 19) % 30 = (11 * (y % 19)) % 30 := by omega
        change (-119400 + (11 * y + y / 19)) % 30 ≠ 29
        omega
      · rw [late]
        have metonic : (11 * y + y / 19) % 30 = (11 * (y % 19)) % 30 := by omega
        change (-119401 + (11 * y + y / 19)) % 30 ≠ 29
        omega

private theorem mainOffset_of_rebase (year y : Int) (shift : y = year + 11103600)
    (ylo : 0 ≤ y) (yhi : y ≤ 27767435) (exception : y ≠ 27767417) :
    mainOffset year = offset year := by
  let c := y / 100
  let g := 8 * c / 25 - (c - c / 4) + (11 * y + y / 19)
  have glo : 0 ≤ g := by
    clear shift
    dsimp only [g, c]
    have hc : 0 ≤ y / 100 := by omega
    have hl : 0 ≤ 8 * (y / 100) / 25 := Int.ediv_nonneg (by omega) (by decide)
    have hq : 0 ≤ (y / 100) / 4 := Int.ediv_nonneg hc (by decide)
    omega
  have ⟨ghi, safe⟩ := epact_window y yhi exception
  have phase : g % 30 = foldedPhase y % 30 := by
    clear shift
    have quarter : (y / 100) / 4 = y / 400 := by omega
    have sum : g = foldedPhase y + (y / 19) * 210 := by
      dsimp only [g, c, foldedPhase]
      rw [quarter]
      omega
    rw [sum]
    generalize foldedPhase y = a
    omega
  have ⟨high, low⟩ := metonic_words y ylo yhi
  unfold mainOffset
  dsimp only
  rw [show word32 (year + 11103600) = y from by rw [← shift]; exact word32_eq ylo (by omega)]
  rw [century_high y ylo yhi, lunar_high c (by dsimp [c]; omega) (by dsimp [c]; omega)]
  rw [high, show bit (0x90000000 < word32 (word64
    (y * (2^32 / 19 + 1 + 11 * 2^32)))) = bit (10 < y % 19) from by simp only [bit, low]]
  have weekdayBase : y + y / 4 - (c - c / 4) = marchYear y := by
    clear shift
    unfold marchYear c
    omega
  rw [weekdayBase]
  change word32
    (let i := (word32 g + 2 * (word64 (word32 g * (2^32 / 30 + 1)) / 2^32)) % 32
     let j := 31 - i - bit (i ≤ bit (10 < y % 19))
     j + word32 ((marchYear y + j) * (2^32 * 6 / 7)) / 2^29 - 3) = offset year
  dsimp only
  rw [word32_eq glo (by omega), epact_high g glo ghi safe, padded_mod30, phase]
  let t := foldedPhase y % 30
  let j := 31 - t - bit (t ≤ bit (10 < y % 19))
  change word32 (j + word32 ((marchYear y + j) * 3681400539) / 536870912 - 3) = offset year
  have hj : j = fullMoonOffset year + 3 := by
    have := foldedMoon year
    dsimp only at this
    rw [← shift] at this
    change 28 - t - bit (t ≤ bit (10 < y % 19)) = fullMoonOffset year at this
    unfold j
    omega
  have moonBounds := fullMoonOffset_bounds year
  rw [show (marchYear y + j) * 3681400539 = 3681400539 * (marchYear y + j) + 0 by
      omega, weekday_word (marchYear y + j) 0 0
    (by clear shift; unfold marchYear; omega) (by clear shift; unfold marchYear; omega), hj]
  have hw : (marchYear y + (fullMoonOffset year + 3) - 0) % 7 =
      (marchYear year + 3 + fullMoonOffset year) % 7 := by
    rw [Int.sub_zero, shift, foldedWeekday]
    omega
  rw [hw]
  have result : fullMoonOffset year + 3 + (7 - (marchYear year + 3 + fullMoonOffset year) % 7) - 3 =
      offset year := by unfold offset; dsimp only; omega
  rw [result]
  exact word32_eq (offset_bounds year).1 (by have := (offset_bounds year).2; omega)

theorem mainOffset_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 16663835) :
    mainOffset year = offset year := by
  by_cases exceptional : year = 16663817
  · subst year
    decide
  · exact mainOffset_of_rebase year (year + 11103600) rfl (by omega) (by omega) (by omega)

theorem articleOffset_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 2147483647) :
    articleOffset year = offset year := by
  let y := year + 11103600
  have ylo : 0 ≤ y := by dsimp [y]; omega
  have yhi : y ≤ 2158587247 := by dsimp [y]; omega
  unfold articleOffset
  dsimp only
  rw [show word32 (year + 11103600) = y from word32_eq ylo (by omega),
    readablePhase_eq y ylo yhi]
  let t := foldedPhase y % 30
  let j := 31 - t - bit (t ≤ bit (10 < y % 19))
  change word32 (j + (7 - word32 (marchYear y + j) % 7) - 3) = offset year
  have hj : j = fullMoonOffset year + 3 := by
    have := foldedMoon year
    dsimp only at this
    change 28 - t - bit (t ≤ bit (10 < y % 19)) = fullMoonOffset year at this
    unfold j
    omega
  have moonBounds := fullMoonOffset_bounds year
  rw [hj, word32_eq (x := marchYear y + (fullMoonOffset year + 3))
    (by unfold marchYear; omega) (by unfold marchYear; omega)]
  rw [foldedWeekday year]
  have result : fullMoonOffset year + 3 + (7 - (marchYear year + (fullMoonOffset year + 3)) % 7) - 3 =
      offset year := by unfold offset; dsimp only; omega
  rw [result]
  exact word32_eq (offset_bounds year).1 (by have := (offset_bounds year).2; omega)

-- Robison's bias keeps the scaled signed numerator in the quotient bucket
-- for every signed 32-bit input, including negative remainders.
private theorem robison30 (x : Int) (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    (286331153 * x + 143165576) / 2^33 = x / 30 := by
  change (286331153 * x + 143165576) / 8589934592 = x / 30
  rw [Int.ediv_eq_iff_of_pos (by decide)]
  omega

private theorem readable_mod30 (x : Int) (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    word32 (x - 30 * ((286331153 * x + 143165576) / 2^33)) = x % 30 := by
  rw [robison30 x lo hi, ← Int.emod_def]
  exact word32_eq (by omega) (by omega)

-- Multiplication and addition depend only on the low word, including when
-- the signed anchor happens to be March 21 (offset -1).
private theorem word32_mul_add (x d scale bias : Int) :
    word32 ((x + word32 d) * scale + bias) = word32 ((x + d) * scale + bias) := by
  unfold word32
  have product : ((x + d % 2^32) * scale) % 2^32 = ((x + d) * scale) % 2^32 := by
    rw [Int.mul_emod (x + d % 2^32), Int.add_emod_emod, ← Int.mul_emod]
  calc
    _ = (((x + d % 2^32) * scale) % 2^32 + bias) % 2^32 := (Int.emod_add_emod ..).symm
    _ = (((x + d) * scale) % 2^32 + bias) % 2^32 := by rw [product]
    _ = _ := Int.emod_add_emod ..

-- The uniform drift bound handles all but the last 30 adjusted years.
-- In the tail a drift above 2^29 can only affect the first bucket.
private theorem readable_weekday_drift (y : Int) (hi : y ≤ 144012181)
    (moon : Int) (moonHi : moon ≤ 27)
    (moonEq : moon = 28 - foldedPhase y % 30 -
      bit (foldedPhase y % 30 ≤ bit (10 < y % 19))) :
    3 * (marchYear y + moon) + 65536 ≤ 536870912 * (7 - (marchYear y + moon - 4) % 7) := by
  by_cases tail : y < 144012152
  · unfold marchYear
    omega
  · have checked : ∀ j : Fin 30,
        let y := 144012152 + (j.val : Int)
        let t := foldedPhase y % 30
        let moon := 28 - t - bit (t ≤ bit (10 < y % 19))
        let x := marchYear y + moon
        3 * x + 65536 ≤ 536870912 * (7 - (x - 4) % 7) := by decide
    let j : Fin 30 := ⟨(y - 144012152).toNat, by omega⟩
    have hy : 144012152 + (j.val : Int) = y := by dsimp only [j]; omega
    have h := checked j
    dsimp only at h
    rw [hy] at h
    rw [moonEq]
    exact h

theorem readableOffset_eq (year : Int) (lo : -73803600 ≤ year) (hi : year ≤ 70208581) :
    readableOffset year = offset year := by
  let shifted := year + 62700000
  let y := shifted + 11103600
  have ylo : 0 ≤ y := by dsimp only [y, shifted]; omega
  have yhi : y ≤ 144012181 := by dsimp only [y, shifted]; omega
  have shift : word32 (year + 73803600) = y := by
    have hy : year + 73803600 = y := by dsimp only [y, shifted]; omega
    rw [hy]
    exact word32_eq ylo (by omega)
  have phaseLo : -2147483648 ≤ foldedPhase y := by
    unfold foldedPhase
    omega
  have phaseHi : foldedPhase y < 2147483648 := by
    unfold foldedPhase
    omega
  unfold readableOffset
  dsimp only
  rw [shift, readablePhase_eq y ylo (by omega), readable_mod30 _ phaseLo phaseHi]
  have moonEq : 28 - foldedPhase y % 30 - bit (foldedPhase y % 30 ≤ bit (10 < y % 19)) =
    fullMoonOffset shifted := foldedMoon shifted
  rw [moonEq]
  let moon := fullMoonOffset shifted
  change word32 (word32 moon + word32 ((marchYear y + word32 moon) * 3681400539 +
    2454257664) / 536870912) = offset year
  rw [word32_mul_add, Int.mul_comm (marchYear y + moon) 3681400539]
  have moonBounds : -1 ≤ moon ∧ moon ≤ 27 := fullMoonOffset_bounds shifted
  have weekdayLo : 0 < 3 * (marchYear y + moon) + 4294967296 * 4 - 7 * 2454257664 := by
    unfold marchYear
    omega
  have weekdayHi := readable_weekday_drift y yhi moon moonBounds.2 moonEq.symm
  rw [weekday_word _ _ _ weekdayLo (by
    rw [Int.add_sub_assoc]
    exact weekdayHi)]
  have weekday : (marchYear y + moon - 4) % 7 = (marchYear shifted + 3 + moon) % 7 := by
    rw [(fold shifted).2.2]
    omega
  rw [weekday]
  change (word32 moon + (7 - (marchYear shifted + 3 + moon) % 7)) % 4294967296 = offset year
  rw [show word32 moon = moon % 4294967296 from rfl, Int.emod_add_emod]
  change word32 (offset shifted) = offset year
  rw [word32_eq (offset_bounds shifted).1 (by have := (offset_bounds shifted).2; omega)]
  exact offset_period year 11

theorem packedDate_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 16663835) :
    packedDate year = date year := by
  unfold packedDate date dateOfOffset
  dsimp only
  rw [mainOffset_eq year lo hi]
  have bounds := offset_bounds year
  rw [word32_eq (by omega) (by omega)]
  generalize offset year = days at *
  by_cases march : days < 10
  · rw [ite_eq_left march]
    have month : (days + 118) / 32 = 3 := by omega
    have day : (days + 118) % 32 + (days + 118) / 128 = 22 + days := by omega
    rw [month, day]
    rfl
  · rw [ite_eq_right march]
    have month : (days + 118) / 32 = 4 := by omega
    have day : (days + 118) % 32 + (days + 118) / 128 = days - 9 := by omega
    rw [month, day]
    rfl

private theorem positive_mod30 (x : Int) :
    (if x.tmod 30 < 0 then x.tmod 30 + 30 else x.tmod 30) = x % 30 := by
  rw [Int.tmod_eq_emod]
  split <;> split <;> omega

theorem comparatorOffset_eq (year : Int) (lo : 0 ≤ year) (hi : year ≤ 1717986918) :
    comparatorOffset year = offset year := by
  unfold comparatorOffset
  dsimp only
  simp only [Int.tdiv_eq_ediv_of_nonneg lo, Int.tmod_eq_emod_of_nonneg lo]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega), positive_mod30]
  rw [Int.mul_comm (year / 100 + 1) 3]
  have moon : 28 - (epact year + bit (epact year = 0 ∨ (epact year = 1 ∧ 10 < year % 19))) =
      fullMoonOffset year := by
    unfold fullMoonOffset bit
    dsimp only
    omega
  change signed32 (word32 (28 - (epact year + bit (epact year = 0 ∨
      (epact year = 1 ∧ 10 < year % 19)))) + 7 - word32 (marchYear year + 3 +
      word32 (28 - (epact year + bit (epact year = 0 ∨
      (epact year = 1 ∧ 10 < year % 19))))) % 7) = offset year
  rw [moon]
  let d := fullMoonOffset year
  have moonBounds : -1 ≤ d ∧ d ≤ 27 := fullMoonOffset_bounds year
  have weekday : word32 (marchYear year + 3 + word32 d) = marchYear year + 3 + d := by
    change (marchYear year + 3 + d % 4294967296) % 4294967296 = _
    rw [Int.add_emod_emod]
    exact word32_eq (by unfold marchYear; omega) (by unfold marchYear; omega)
  rw [weekday]
  have result : d + 7 - (marchYear year + 3 + d) % 7 = offset year := by
    unfold offset
    dsimp only
    omega
  have output : signed32 (word32 d + 7 - (marchYear year + 3 + d) % 7) =
      signed32 (d + 7 - (marchYear year + 3 + d) % 7) := by
    unfold signed32 word32
    generalize 7 - (marchYear year + 3 + d) % 7 = w
    omega
  rw [output, result]
  exact signed32_eq (by have := (offset_bounds year).1; omega)
    (by have := (offset_bounds year).2; omega)

end Silmaril.Proofs.Numeric.Gregorian.Easter

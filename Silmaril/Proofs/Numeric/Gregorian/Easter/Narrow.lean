module

public import Silmaril.Numeric.Gregorian.Easter.Defs
import Silmaril.Proofs.Numeric.Gregorian.Easter.Computus

/-! Refinement of the packed-table source on its independent range. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.Easter

open Silmaril.Numeric.Gregorian.Easter
open Silmaril.Numeric.Gregorian.Easter.Source

private theorem word32_eq {x : Int} (lo : 0 ≤ x) (hi : x < 4294967296) : word32 x = x :=
  Int.emod_eq_of_lt lo hi

private theorem narrow_metonic (y : Int) (lo : 1894 ≤ y) (hi : y ≤ 2199) :
    word32 (word32 y - word64 (word32 y * 226050911) / 2^32 * 19) = y % 19 := by
  rw [word32_eq (by omega : 0 ≤ y) (by omega)]
  have fit : word64 (y * 226050911) = y * 226050911 :=
    Int.emod_eq_of_lt (by omega) (by change y * 226050911 < 18446744073709551616; omega)
  rw [fit]
  have high : y * 226050911 / 4294967296 = y / 19 := by
    rw [Int.ediv_eq_iff_of_pos (by decide)]
    omega
  change word32 (y - y * 226050911 / 4294967296 * 19) = y % 19
  rw [high, Int.mul_comm (y / 19), ← Int.emod_def]
  exact word32_eq (by omega) (by omega)

-- Here the reciprocal rounds up. The drift is less than 2^61 over the
-- entire UInt32 domain, which prevents a carry into the next bucket.
private theorem narrow_weekday_word (rd : Int) (lo : 0 ≤ rd) (hi : rd < 4294967296) :
    word64 (rd * ((2^40 / 7 + 1) * 2^24)) / 2^61 = rd % 7 := by
  let low := (18446744073709551616 * (rd % 7) + rd * 83886080) / 7
  have product : rd * 2635249153399062528 = low + rd / 7 * 18446744073709551616 := by
    dsimp only [low]
    omega
  have bounds : 0 ≤ low ∧ low < 18446744073709551616 := by dsimp only [low]; omega
  change (rd * 2635249153399062528) % 18446744073709551616 / 2305843009213693952 = rd % 7
  rw [product, Int.add_mul_emod_self_right, Int.emod_eq_of_lt bounds.1 bounds.2]
  rw [Int.ediv_eq_iff_of_pos (by decide)]
  dsimp only [low]
  omega

private def sundayOffset (year : Int) : Int := (4 - marchYear year) % 7

private theorem narrow_weekday (year : Int) (lo : 1894 ≤ year) (hi : year ≤ 2199) :
    let yrs := word32 (year + 400)
    let cen := yrs / 100
    let rd := word32 (cen - yrs - yrs / 4 - cen / 4)
    word64 (rd * ((2^40 / 7 + 1) * 2^24)) / 2^61 = sundayOffset year := by
  dsimp only
  rw [word32_eq (by omega : 0 ≤ year + 400) (by omega), narrow_weekday_word]
  · have negYear : (year + 400) / 100 - (year + 400) - (year + 400) / 4 -
        (year + 400) / 100 / 4 = -marchYear year - 497 := by
      have quarter : (year + 400) / 100 / 4 = year / 400 + 1 := by omega
      rw [quarter]
      unfold marchYear
      omega
    rw [negYear]
    have wrapped : word32 (-marchYear year - 497) = -marchYear year - 497 + 4294967296 := by
      change (-marchYear year - 497) % 4294967296 = _
      rw [Int.emod_eq_add_self_emod]
      exact Int.emod_eq_of_lt (by unfold marchYear; omega) (by unfold marchYear; omega)
    rw [wrapped]
    unfold sundayOffset
    omega
  · exact Int.emod_nonneg _ (by decide)
  · exact Int.emod_lt_of_pos _ (by decide)

private theorem offset_from_sunday (year : Int) :
    offset year = fullMoonOffset year + (7 - (fullMoonOffset year - sundayOffset year) % 7) := by
  unfold offset sundayOffset
  dsimp only
  omega

-- The centuries 19, 20 and 21 share a lunar phase in this profile.
private def narrowMoon (a : Int) : Int :=
  let t := (5 + 11 * a) % 30
  28 - t - bit (t = 0 ∨ (t = 1 ∧ 10 < a))

private theorem narrow_moon (year : Int) (lo : 1900 ≤ year) (hi : year ≤ 2199) :
    fullMoonOffset year = narrowMoon (year % 19) := by
  have century : year / 100 = 19 ∨ year / 100 = 20 ∨ year / 100 = 21 := by omega
  have phase : epact year = (5 + 11 * (year % 19)) % 30 := by
    unfold epact
    dsimp only
    rcases century with h | h | h <;> rw [h] <;> omega
  unfold fullMoonOffset narrowMoon bit
  dsimp only
  rw [phase]

-- Only two table entries need to exclude a weekday residue. Each Metonic
-- residue fixes the year to 19*q + a with q in 100..115.
private theorem narrow_unreachable (year : Int) (lo : 1900 ≤ year) (hi : year ≤ 2199) :
    ¬ (year % 19 = 14 ∧ sundayOffset year = 5) ∧
      ¬ (year % 19 = 15 ∧ sundayOffset year = 1) := by
  have entries : ∀ j : Fin 16,
      let q := 100 + (j.val : Int)
      sundayOffset (19 * q + 14) ≠ 5 ∧
        (19 * q + 15 ≤ 2199 → sundayOffset (19 * q + 15) ≠ 1) := by decide
  let j : Fin 16 := ⟨(year / 19 - 100).toNat, by omega⟩
  have quotient : 100 + (j.val : Int) = year / 19 := by dsimp only [j]; omega
  have h := entries j
  dsimp only at h
  rw [quotient] at h
  constructor
  · rintro ⟨residue, sunday⟩
    have y : 19 * (year / 19) + 14 = year := by omega
    rw [y] at h
    exact h.1 sunday
  · rintro ⟨residue, sunday⟩
    have y : 19 * (year / 19) + 15 = year := by omega
    rw [y] at h
    exact h.2 hi sunday

private theorem narrow_table (a z : Int) (alo : 0 ≤ a) (ahi : a < 19) (zlo : 0 ≤ z) (zhi : z < 7)
    (reachable1 : ¬ (a = 14 ∧ z = 5)) (reachable2 : ¬ (a = 15 ∧ z = 1)) :
    narrowSelect a z = narrowMoon a + (7 - (narrowMoon a - z) % 7) := by
  have entries : ∀ (i : Fin 19) (j : Fin 7),
      let a := (i.val : Int)
      let z := (j.val : Int)
      ¬ (a = 14 ∧ z = 5) → ¬ (a = 15 ∧ z = 1) →
        narrowSelect a z = narrowMoon a + (7 - (narrowMoon a - z) % 7) := by decide
  let i : Fin 19 := ⟨a.toNat, by omega⟩
  let j : Fin 7 := ⟨z.toNat, by omega⟩
  have ai : (i.val : Int) = a := by dsimp only [i]; omega
  have zj : (j.val : Int) = z := by dsimp only [j]; omega
  have h := entries i j
  dsimp only at h
  rw [ai, zj] at h
  exact h reachable1 reachable2

theorem narrowOffset_eq (year : Int) (lo : 1894 ≤ year) (hi : year ≤ 2199) :
    narrowOffset year = offset year := by
  change word32 (narrowSelect (word32 (word32 year -
    word64 (word32 year * 226050911) / 2^32 * 19))
    (let yrs := word32 (year + 400)
     let cen := yrs / 100
     let rd := word32 (cen - yrs - yrs / 4 - cen / 4)
     word64 (rd * ((2^40 / 7 + 1) * 2^24)) / 2^61)) = offset year
  rw [narrow_metonic year lo hi, narrow_weekday year lo hi]
  by_cases standard : 1900 ≤ year
  · have ⟨r1, r2⟩ := narrow_unreachable year standard hi
    rw [narrow_table _ _ (by omega) (by omega) (by unfold sundayOffset; omega)
      (by unfold sundayOffset; omega) r1 r2, ← narrow_moon year standard hi,
      ← offset_from_sunday]
    exact word32_eq (offset_bounds year).1 (by have := (offset_bounds year).2; omega)
  · have early : ∀ j : Fin 6,
        let y := 1894 + (j.val : Int)
        word32 (narrowSelect (y % 19) (sundayOffset y)) = offset y := by decide
    let j : Fin 6 := ⟨(year - 1894).toNat, by omega⟩
    have hy : 1894 + (j.val : Int) = year := by dsimp only [j]; omega
    have h := early j
    dsimp only at h
    rwa [hy] at h

end Silmaril.Proofs.Numeric.Gregorian.Easter

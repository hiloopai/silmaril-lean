module

public import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Operational.Defs
import Silmaril.Languages.Starlark.Binary64.Thms
import Init.Data.Nat.Div.Lemmas

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64

set_option exponentiation.threshold 1100 in
private theorem denom_pos : 0 < decimalDenominator := Nat.two_pow_pos 1074

attribute [local irreducible] decimalDenominator

private theorem steps_bounds (upper lower : Nat) (pos : 0 < lower) (le : lower ≤ upper) :
    lower * 10 ^ decadeSteps upper lower pos ≤ upper ∧
    upper < lower * 10 ^ (decadeSteps upper lower pos + 1) := by
  rw [decadeSteps]
  split
  · rename_i fits
    simpa only [Nat.pow_succ', Nat.mul_assoc] using
      steps_bounds upper (lower * 10) (by omega) fits
  · simpa using ⟨le, Nat.lt_of_not_ge ‹¬ lower * 10 ≤ upper›⟩
termination_by upper + 1 - lower
decreasing_by omega

private theorem steps_unique {upper lower i j : Nat}
    (a : lower * 10 ^ i ≤ upper ∧ upper < lower * 10 ^ (i + 1))
    (b : lower * 10 ^ j ≤ upper ∧ upper < lower * 10 ^ (j + 1)) : i = j := by
  have not_lt (i j : Nat) (hi : upper < lower * 10 ^ (i + 1)) (hj : lower * 10 ^ j ≤ upper) : ¬ i < j := by
    intro lt
    have powers : 10 ^ (i + 1) ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) lt
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left lower powers) hj)) hi
  exact Nat.le_antisymm (Nat.le_of_not_lt (not_lt j i b.2 a.1)) (Nat.le_of_not_lt (not_lt i j a.2 b.1))

private theorem normalizes_run (magnitude : Nat) (pos : 0 < magnitude) :
    ScientificNormalizes magnitude (scientificDecade magnitude pos) := by
  unfold scientificDecade
  split
  · rename_i le
    exact .atOrAboveOne (steps_bounds _ _ denom_pos le).1 (steps_bounds _ _ denom_pos le).2
  · rename_i small
    have bounds := steps_bounds (decimalDenominator - 1) magnitude pos (by omega)
    exact .belowOne (by omega) (by omega)

private theorem ratio_bounds {magnitude : Nat} {decade : ScientificDecade}
    (h : ScientificNormalizes magnitude decade) :
    0 < (decade.ratio magnitude).2 ∧ (decade.ratio magnitude).2 ≤ (decade.ratio magnitude).1 ∧
      (decade.ratio magnitude).1 < (decade.ratio magnitude).2 * 10 := by
  cases h with
  | atOrAboveOne lo hi =>
    exact ⟨Nat.mul_pos denom_pos (Nat.pow_pos (by decide)), lo, by simpa [ScientificDecade.ratio,
      Nat.pow_succ, Nat.mul_assoc] using hi⟩
  | belowOne lo hi =>
    exact ⟨denom_pos, hi, by
      simp only [ScientificDecade.ratio, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right lo (by decide : 0 < 10)⟩

private theorem normalized_pos {magnitude : Nat} {decade : ScientificDecade}
    (h : ScientificNormalizes magnitude decade) : 0 < magnitude := by
  cases magnitude with
  | succ => exact Nat.succ_pos _
  | zero =>
    cases h with
    | atOrAboveOne lo _ => exact Nat.lt_of_lt_of_le (Nat.mul_pos denom_pos (Nat.pow_pos (by decide))) lo
    | belowOne _ hi =>
      simp only [Nat.zero_mul] at hi
      exact Nat.lt_of_lt_of_le denom_pos hi

theorem scientificNormalizes_iff (magnitude : Nat) (pos : 0 < magnitude) (decade : ScientificDecade) :
    ScientificNormalizes magnitude decade ↔ scientificDecade magnitude pos = decade := by
  constructor
  · intro h
    cases h with
    | atOrAboveOne lo hi =>
      have le := Nat.le_trans (Nat.le_mul_of_pos_right decimalDenominator (Nat.pow_pos (by decide : 0 < 10))) lo
      simp only [scientificDecade, ite_eq_left le, ScientificDecade.nonnegative.injEq]
      exact steps_unique (steps_bounds _ _ denom_pos le) ⟨lo, hi⟩
    | belowOne lo hi =>
      have small := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right magnitude (Nat.pow_pos (by decide : 0 < 10))) lo
      simp only [scientificDecade, ite_eq_right (Nat.not_le_of_gt small), ScientificDecade.negative.injEq]
      exact steps_unique (steps_bounds (decimalDenominator - 1) magnitude pos (by omega))
        ⟨by omega, by omega⟩
  · rintro rfl
    exact normalizes_run magnitude pos

private theorem round_parts {num den q r : Nat} (pos : 0 < den)
    (split : num = q * den + r) (fits : r < den) :
    roundNearestEven num den =
      if den < r * 2 then q + 1 else if den = r * 2 ∧ q % 2 = 1 then q + 1 else q := by
  have qEq : num / den = q := by
    rw [split, Nat.mul_comm q, Nat.mul_add_div pos, Nat.div_eq_of_lt fits, Nat.add_zero]
  have rEq : num % den = r := by rw [split, Nat.mul_add_mod', Nat.mod_eq_of_lt fits]
  simp only [roundNearestEven, qEq, rEq]

private theorem round_eq {num den rounded : Nat} (pos : 0 < den)
    (h : ScientificRounds num den rounded) : roundNearestEven num den = rounded := by
  cases h with
  | @down q r split low =>
    rw [round_parts pos split (by omega)]
    simp [show ¬ den < r * 2 by omega, show den ≠ r * 2 by omega]
  | up split fits high => simp [round_parts pos split fits, high]
  | tieEven split tie even => rw [round_parts pos split (by omega)]; simp [tie.symm, even]
  | tieOdd split tie odd => rw [round_parts pos split (by omega)]; simp [tie.symm, odd]

theorem scientificRounds_iff (num den rounded : Nat) (pos : 0 < den) :
    ScientificRounds num den rounded ↔ roundNearestEven num den = rounded := by
  constructor
  · exact round_eq pos
  · rintro rfl
    let q := num / den
    let r := num % den
    have split : num = q * den + r := (Nat.div_add_mod' ..).symm
    have fits : r < den := Nat.mod_lt _ pos
    rw [round_parts pos split fits]
    by_cases low : r * 2 < den
    · simpa [show ¬ den < r * 2 by omega, show den ≠ r * 2 by omega] using
        ScientificRounds.down split low
    by_cases high : den < r * 2
    · simpa [high] using ScientificRounds.up split fits high
    have tie : r * 2 = den := by omega
    by_cases even : q % 2 = 0
    · simpa [high, even] using ScientificRounds.tieEven split tie even
    · have odd : q % 2 = 1 := by omega
      simpa [high, tie.symm, odd] using ScientificRounds.tieOdd split tie odd

private theorem rounded_bounds {num den : Nat} (pos : 0 < den) (lo : den ≤ num) (hi : num < den * 10) :
    decimalScale ≤ roundNearestEven (num * decimalScale) den ∧
      roundNearestEven (num * decimalScale) den ≤ 10 * decimalScale := by
  have lo' : decimalScale ≤ num * decimalScale / den := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [Nat.mul_comm decimalScale]; exact Nat.mul_le_mul_right _ lo)
  have hi' : num * decimalScale / den < 10 * decimalScale := (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.mul_comm (10 * decimalScale), ← Nat.mul_assoc];
    exact Nat.mul_lt_mul_of_pos_right hi (by decide))
  simp only [roundNearestEven]
  split <;> (try split) <;> omega

private theorem carry_eq {rounded digits : Nat} {e exponent : Int}
    (h : ScientificCarries rounded e digits exponent) : scientificCarry rounded e = (digits, exponent) := by
  cases h with
  | stays _ hi => simp [scientificCarry, Nat.ne_of_lt hi]
  | advances => simp [scientificCarry]

private theorem digits_eq {magnitude digits : Nat} {exponent : Int}
    (h : ScientificDigits magnitude digits exponent) : scientificDigits magnitude = (digits, exponent) := by
  cases h with
  | zero => rfl
  | nonzero normalized rounded carried =>
    have pos := normalized_pos normalized
    simp only [scientificDigits, dite_eq_left pos, (scientificNormalizes_iff _ pos _).mp normalized,
      scientificRounded, round_eq (ratio_bounds normalized).1 rounded, carry_eq carried]

private theorem digits_run (magnitude : Nat) :
    ScientificDigits magnitude (scientificDigits magnitude).1 (scientificDigits magnitude).2 := by
  by_cases pos : 0 < magnitude
  · let decade := scientificDecade magnitude pos
    let rounded := scientificRounded magnitude decade
    have normalized := normalizes_run magnitude pos
    obtain ⟨denPos, lo, hi⟩ := ratio_bounds normalized
    have nearest : ScientificRounds ((decade.ratio magnitude).1 * decimalScale) (decade.ratio magnitude).2 rounded :=
      (scientificRounds_iff ((decade.ratio magnitude).1 * decimalScale) (decade.ratio magnitude).2 rounded
        denPos).mpr (by simp only [rounded, scientificRounded])
    have bounds : decimalScale ≤ rounded ∧ rounded ≤ 10 * decimalScale := rounded_bounds denPos lo hi
    by_cases edge : rounded = 10 * decimalScale
    · have carried : ScientificCarries rounded decade.exponent decimalScale (decade.exponent + 1) := by
        rw [edge]
        exact .advances _
      have ran := ScientificDigits.nonzero normalized nearest carried
      rw [digits_eq ran]
      exact ran
    · have ran := ScientificDigits.nonzero normalized nearest (ScientificCarries.stays (exponent := decade.exponent)
        bounds.1 (Nat.lt_of_le_of_ne bounds.2 edge))
      rw [digits_eq ran]
      exact ran
  · have hz : magnitude = 0 := by omega
    subst magnitude
    exact .zero

theorem scientificDigits_iff (magnitude digits : Nat) (exponent : Int) :
    ScientificDigits magnitude digits exponent ↔ scientificDigits magnitude = (digits, exponent) := by
  constructor
  · exact digits_eq
  · intro h
    simpa only [h] using digits_run magnitude

private theorem suffix_eq {upper : Bool} {exponent : Int} {suffix : String}
    (h : ScientificExponentText upper exponent suffix) : scientificExponentText upper exponent = suffix := by
  cases h with
  | padded small => simp [scientificExponentText, small]
  | full big => simp [scientificExponentText, Nat.not_lt_of_ge big, String.append_assoc]

private theorem suffix_run (upper : Bool) (exponent : Int) :
    ScientificExponentText upper exponent (scientificExponentText upper exponent) := by
  by_cases small : exponent.natAbs < 10
  · have ran := ScientificExponentText.padded (upper := upper) small
    exact suffix_eq ran ▸ ran
  · have ran := ScientificExponentText.full (upper := upper) (Nat.le_of_not_lt small)
    exact suffix_eq ran ▸ ran

theorem scientificExponentText_iff (upper : Bool) (exponent : Int) (suffix : String) :
    ScientificExponentText upper exponent suffix ↔ scientificExponentText upper exponent = suffix := by
  constructor
  · exact suffix_eq
  · rintro rfl
    exact suffix_run upper exponent

theorem scientificFloatText_iff (bits : UInt64) (upper : Bool) (text : String) :
    ScientificFloatText bits upper text ↔ scientificFloatText upper bits = text := by
  constructor
  · intro h
    cases h with
    | positiveInfinity read | negativeInfinity read | nan read =>
      simp [scientificFloatText, (decodes_iff_decode ..).mp read]
    | finite read digits suffix => simp [scientificFloatText, (decodes_iff_decode ..).mp read,
        digits_eq digits, suffix_eq suffix]
  · rintro rfl
    cases read : decode bits with
    | positiveInfinity => simpa [scientificFloatText, read] using
        ScientificFloatText.positiveInfinity (upper := upper) ((decodes_iff_decode ..).mpr read)
    | negativeInfinity => simpa [scientificFloatText, read] using
        ScientificFloatText.negativeInfinity (upper := upper) ((decodes_iff_decode ..).mpr read)
    | nan => simpa [scientificFloatText, read] using
        ScientificFloatText.nan (upper := upper) ((decodes_iff_decode ..).mpr read)
    | finite units =>
      simpa [scientificFloatText, read] using ScientificFloatText.finite
        ((decodes_iff_decode ..).mpr read) (digits_run units.natAbs) (suffix_run upper _)

end Silmaril.Proofs.Languages.Starlark.Binary64

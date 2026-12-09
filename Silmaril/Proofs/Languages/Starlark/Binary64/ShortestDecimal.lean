module

public import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Defs
public import Silmaril.Numeric.Ieee754.DecimalTie
public import Silmaril.Numeric.Ieee754.SignedRationalRounding
public import Silmaril.Languages.Starlark.Binary64.Arithmetic.DecimalLiteral.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64
open Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Ieee754.Binary64Signs (magnitudeBits withSign)
open Silmaril.Numeric.Ieee754.RationalRounding

private theorem before_midpoint {x a b : ℚ} (gap : a < b)
    (closer : |x - a| ≤ |x - b|) : 2 * x ≤ a + b := by
  by_contra! beyond
  have ha : 0 ≤ x - a := by linarith
  by_cases hb : 0 ≤ x - b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at closer
    linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos (by linarith : x - b ≤ 0)] at closer
    linarith

private theorem after_midpoint {x a b : ℚ} (gap : a < b)
    (closer : |x - b| ≤ |x - a|) : a + b ≤ 2 * x := by
  have reflected : |-x - -b| ≤ |-x - -a| := by
    rw [show -x - -b = -(x - b) by ring, show -x - -a = -(x - a) by ring, abs_neg, abs_neg]
    exact closer
  have h := before_midpoint (by linarith : -b < -a) reflected
  linarith

private theorem tied_distances {x a b : ℚ} (gap : a < b) (tie : 2 * x = a + b) :
    |x - a| = |x - b| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ x - a), abs_of_nonpos (by linarith : x - b ≤ 0)]
  linarith

private theorem zero_cell (query : ℚ) (nonnegative : 0 ≤ query) :
    (magnitudeRoundtripCell 0).accepts query = true ↔ roundPositive query = 0 := by
  have first : 0 < magnitude 1 := magnitude_zero ▸ magnitude_strictMono Nat.zero_lt_one
  have halfBelow : magnitude 1 / 2 < overflowThreshold := by
    have small := magnitude_strictMono (show 1 < limit - 1 by decide)
    have large := maxFinite_lt_overflowThreshold
    linarith
  have accept : (magnitudeRoundtripCell 0).accepts query = true ↔ query ≤ magnitude 1 / 2 := by
    have one := Decimal.rational_eq_binaryMagnitude 1 (by decide)
    simp [magnitudeRoundtripCell, Decimal.Interval.accepts_iff, one, nonnegative, magnitude]
  rw [accept, ← UInt64.toNat_inj, roundPositive_toNat]
  change query ≤ magnitude 1 / 2 ↔ roundIndex query = 0
  constructor
  · intro le
    have near := (roundIndex_nearestEven query nonnegative (le.trans_lt halfBelow)).2
    by_contra nonzero
    have idx : 1 ≤ roundIndex query := by omega
    have mag := magnitude_strictMono.monotone idx
    have gap : 0 < magnitude (roundIndex query) := first.trans_le mag
    have chosen := near.1 0
    rw [magnitude_zero] at chosen
    have mid := after_midpoint gap chosen
    have equal : magnitude (roundIndex query) = magnitude 1 := by linarith
    have idxEq := magnitude_strictMono.injective equal
    have tie : 2 * query = 0 + magnitude (roundIndex query) := by linarith
    have tied := near.2 0 (by rw [magnitude_zero]; exact (tied_distances gap tie).symm)
    rw [idxEq] at tied
    simp at tied
  · intro read
    have below : query < overflowThreshold := by
      by_contra! over
      have inf := (roundIndex_overflow_iff query nonnegative).mpr over
      rw [read] at inf
      contradiction
    have near := (roundIndex_nearestEven query nonnegative below).2
    rw [read] at near
    have chosen := near.1 1
    rw [magnitude_zero] at chosen
    have mid := before_midpoint first chosen
    linarith

private theorem positive_word {word : UInt64} (nonzero : word ≠ 0) : 0 < word.toNat := by
  by_contra! zero
  exact nonzero (UInt64.toNat_inj.mp (by change word.toNat = 0; omega))

/-- The cell is exact, not just sufficient for round trip. -/
theorem magnitudeRoundtripCell_iff (word : UInt64) (finite : word.toNat ≤ 0x7fefffffffffffff)
    (query : ℚ) (nonnegative : 0 ≤ query) :
    (magnitudeRoundtripCell word).accepts query = true ↔ roundPositive query = word := by
  by_cases zero : word = 0
  · subst word
    exact zero_cell query nonnegative
  have positive := positive_word zero
  rw [magnitudeRoundtripCell, ite_eq_right zero]
  constructor
  · exact Decimal.accepted_roundtrips word positive finite query
  · intro rounded
    have read : roundIndex query = word.toNat := by rw [← roundPositive_toNat, rounded]
    have below : query < overflowThreshold := by
      by_contra! over
      have inf := (roundIndex_overflow_iff query nonnegative).mpr over
      rw [read] at inf
      exact Nat.ne_of_lt (show word.toNat < limit from Nat.lt_succ_of_le finite) inf
    have near := (roundIndex_nearestEven query nonnegative below).2
    rw [read] at near
    have prev : word.toNat - 1 < word.toNat := by omega
    have next : word.toNat < word.toNat + 1 := Nat.lt_succ_self _
    have loGap := magnitude_strictMono prev
    have hiGap := magnitude_strictMono next
    have lower := after_midpoint loGap (near.1 (word.toNat - 1))
    have upper := before_midpoint hiGap (near.1 (word.toNat + 1))
    rw [Decimal.Interval.accepts_iff, Decimal.roundingInterval_lower_magnitude word positive finite,
      Decimal.roundingInterval_upper_magnitude word finite]
    by_cases even : word.toNat % 2 = 0
    · simp only [Decimal.roundingInterval, beq_iff_eq, ite_eq_left even]
      exact ⟨by linarith, by linarith⟩
    · simp only [Decimal.roundingInterval, beq_iff_eq, ite_eq_right even]
      constructor
      · by_contra! failed
        have tie := tied_distances loGap (by linarith : 2 * query = _)
        exact (near.2 (word.toNat - 1) tie.symm).elim even (Nat.ne_of_lt prev)
      · by_contra! failed
        have tie := tied_distances hiGap (by linarith : 2 * query = _)
        exact (near.2 (word.toNat + 1) tie).elim even (Ne.symm (Nat.ne_of_lt next))

theorem shortestDecimal?_none_iff (bits : UInt64) :
    shortestDecimal? bits = none ↔ 0x7fefffffffffffff < (magnitudeBits bits).toNat := by
  simp only [shortestDecimal?]
  split <;> simp_all

private theorem shortestDecimal_shape {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) :
    let word := magnitudeBits bits
    word.toNat ≤ 0x7fefffffffffffff ∧ out.negative = (F64.ofBits bits).signBit ∧
      out.number = if word = 0 then ⟨0, 0⟩ else (Decimal.shortest word).normalize := by
  simp only [shortestDecimal?] at selected
  split at selected
  · contradiction
  · rename_i finite
    cases selected
    exact ⟨le_of_not_gt finite, rfl, rfl⟩

theorem shortestDecimal?_some_iff (bits : UInt64) (out : ShortestDecimal) :
    shortestDecimal? bits = some out ↔
      let word := magnitudeBits bits
      word.toNat ≤ 0x7fefffffffffffff ∧ out.negative = (F64.ofBits bits).signBit ∧
        out.number = if word = 0 then ⟨0, 0⟩ else (Decimal.shortest word).normalize := by
  constructor
  · exact shortestDecimal_shape
  · rintro ⟨finite, sign, number⟩
    cases out
    simp only [shortestDecimal?, ite_eq_right (not_lt_of_ge finite), Option.some.injEq]
    congr
    · exact sign.symm
    · exact number.symm

theorem shortestDecimal_roundtrips {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) : roundSigned out.negative out.number.value = bits := by
  obtain ⟨finite, sign, number⟩ := shortestDecimal_shape selected
  rw [sign]
  apply roundSigned_of_magnitude
  rw [number]
  by_cases zero : magnitudeBits bits = 0
  · simp [zero, Decimal.Number.value]
  · rw [ite_eq_right zero]
    exact (Decimal.shortest_normalized_roundtrips _ (positive_word zero) finite).2

theorem shortestDecimal_optimal {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) (nonzero : magnitudeBits bits ≠ 0) :
    let word := magnitudeBits bits
    out.number.Normalized ∧ out.number.significantDigits ≤ 17 ∧
      ∀ other : Decimal.Number, 0 < other.coefficient → roundPositive other.value = word →
        out.number.significantDigits ≤ other.significantDigits ∧
          (other.significantDigits = out.number.significantDigits →
            |Decimal.rational word - out.number.value| ≤ |Decimal.rational word - other.value|) := by
  obtain ⟨finite, _, number⟩ := shortestDecimal_shape selected
  let word := magnitudeBits bits
  have wordNonzero : word ≠ 0 := nonzero
  have pos := positive_word wordNonzero
  have normalized := (Decimal.shortest_normalized_roundtrips word pos finite).1
  have normalizedDigits : (Decimal.shortest word).normalize.significantDigits =
      (Decimal.shortest word).significantDigits := by
    simp only [Decimal.Number.significantDigits, Decimal.Number.normalize_of_normalized _ normalized]
  obtain ⟨digits, _, bound, _, lengthEq, _⟩ := Decimal.shortest_global_minimum word pos finite
  have outEq : out.number = (Decimal.shortest word).normalize := by simpa only [ite_eq_right nonzero] using number
  change out.number.Normalized ∧ _
  rw [outEq, normalizedDigits]
  refine ⟨normalized, lengthEq.le.trans bound, ?_⟩
  intro other positive rounded
  have accepted := (magnitudeRoundtripCell_iff word finite other.value
    (mul_nonneg (Nat.cast_nonneg _) (Decimal.power_positive other.exponent).le)).mpr rounded
  have inside : (Decimal.roundingInterval word).accepts other.value = true := by
    simpa only [magnitudeRoundtripCell, ite_eq_right wordNonzero] using accepted
  refine ⟨Decimal.shortest_significantDigits_minimal word pos finite other positive inside, ?_⟩
  intro equal
  rw [Decimal.Number.normalize_value]
  exact Decimal.shortest_nearest_minimal word pos finite other positive equal.le inside

set_option exponentiation.threshold 1100 in
private theorem value_window (word : UInt64) (positive : 0 < word.toNat)
    (finite : word.toNat ≤ 0x7fefffffffffffff) {query : ℚ}
    (accepted : (Decimal.roundingInterval word).accepts query = true) :
    Decimal.power (-324) < query ∧ query < Decimal.power 309 := by
  obtain ⟨lo, hi, _, _⟩ := Decimal.accepted_midpoints word positive finite query accepted
  have loMag := magnitude_strictMono.monotone (show 1 ≤ word.toNat by omega)
  have loPrev : 0 ≤ magnitude (word.toNat - 1) := BinaryMagnitude.value_nonneg 52 1023 _
  have hiMag := magnitude_strictMono.monotone (show word.toNat ≤ limit from Nat.le_trans finite (by decide))
  have hiNext := magnitude_strictMono.monotone (show word.toNat + 1 ≤ limit from Nat.succ_le_succ finite)
  have low : 2 * Decimal.power (-324) < magnitude 1 := by
    norm_num [Decimal.power, magnitude, BinaryMagnitude.value, BinaryMagnitude.significand,
      BinaryMagnitude.radix, BinaryMagnitude.spacing]
  have high : magnitude limit < Decimal.power 309 := by
    rw [magnitude_limit]
    norm_num [Decimal.power]
  exact ⟨by linarith, by linarith⟩

private theorem exponent_window (number : Decimal.Number) (normal : number.Normalized)
    (length : number.significantDigits ≤ 17) (low : Decimal.power (-324) < number.value)
    (high : number.value < Decimal.power 309) : -340 ≤ number.exponent ∧ number.exponent ≤ 308 := by
  have length' : (toString number.coefficient).length ≤ 17 := by
    simpa only [Decimal.Number.significantDigits, number.normalize_of_normalized normal] using length
  have coeffLT : number.coefficient < 10 ^ (17 : Nat) :=
    (Nat.length_repr_le_iff (by decide : 0 < 17)).mp length'
  have coeffSmall : (number.coefficient : ℚ) < Decimal.power 17 := by
    have powerEq : Decimal.power 17 = (10 : ℚ) ^ (17 : Nat) := zpow_natCast _ _
    rw [powerEq]
    exact_mod_cast coeffLT
  have coeffLarge : (1 : ℚ) ≤ number.coefficient := by exact_mod_cast normal.1
  constructor
  · by_contra! tooLow
    have e : number.exponent + 17 ≤ -324 := by omega
    have lt := mul_lt_mul_of_pos_right coeffSmall (Decimal.power_positive number.exponent)
    have window := Decimal.power_mono e
    rw [Decimal.power_add, mul_comm (Decimal.power number.exponent)] at window
    exact (not_lt_of_ge (le_trans lt.le window)) low
  · by_contra! tooHigh
    have e : 309 ≤ number.exponent := by omega
    have window := (Decimal.power_mono e).trans (le_mul_of_one_le_left (Decimal.power_positive _).le coeffLarge)
    exact (not_lt_of_ge window) high

theorem shortestDecimal_literal_roundtrips {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) :
    (decimalToFinite? out.number.coefficient out.number.exponent).map (withSign out.negative) = some bits := by
  obtain ⟨finite, sign, shape⟩ := shortestDecimal_shape selected
  let word := magnitudeBits bits
  by_cases zero : word = 0
  · change out.number = (if word = 0 then _ else _) at shape
    rw [ite_eq_left zero] at shape
    have rebuild := Binary64Signs.withSign_magnitudeBits bits
    change withSign (F64.ofBits bits).signBit word = bits at rebuild
    rw [zero] at rebuild
    simp [shape, sign, decimalToFinite?_zero, rebuild]
  · obtain ⟨normal, digits, _⟩ := shortestDecimal_optimal selected zero
    have accepted : (Decimal.roundingInterval word).accepts out.number.value = true := by
      change out.number = (if word = 0 then _ else _) at shape
      rw [ite_eq_right zero] at shape
      rw [shape, Decimal.Number.normalize_value]
      exact Decimal.shortest_accepts_of_positive_finite word (positive_word zero) finite
    obtain ⟨low, high⟩ := value_window word (positive_word zero) finite accepted
    obtain ⟨emin, emax⟩ := exponent_window out.number normal digits low high
    have bounded : out.number.exponent.natAbs ≤ 4096 := by omega
    have parsed : decimalToFinite? out.number.coefficient out.number.exponent = some word := by
      apply (decimalToFinite?_some_iff (Nat.ne_of_gt normal.1) bounded word).mpr
      have roundtrip := Decimal.accepted_roundtrips word (positive_word zero) finite out.number.value accepted
      have below := (Decimal.accepted_positive_below_overflow word (positive_word zero) finite _ accepted).2
      rw [decimalMagnitude_eq]
      exact ⟨below, roundtrip.symm⟩
    rw [parsed, Option.map_some, sign, Binary64Signs.withSign_magnitudeBits]

end Silmaril.Proofs.Languages.Starlark.Binary64

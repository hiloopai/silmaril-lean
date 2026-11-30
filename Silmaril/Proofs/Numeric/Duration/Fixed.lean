module

public import Silmaril.Numeric.Duration.Fixed.Defs

public section

namespace Silmaril.Proofs.Numeric.Duration.Fixed

open Silmaril.Numeric.Duration.Fixed

variable {period other target : Period} {repr otherRepr targetRepr : Representation}

theorem ofTicks_eq_ok_iff {ticks : Int} {result : Value period repr} :
    ofTicks period repr ticks = .ok result ↔ ticks = result.ticks := by
  constructor
  · intro h
    unfold ofTicks at h
    split at h
    · exact congrArg Value.ticks (Except.ok.inj h)
    · contradiction
  · intro h
    cases result
    cases h
    simp [ofTicks, *]

theorem ofTicks_eq_outOfRange_iff {ticks : Int} :
    ofTicks period repr ticks = .error .outOfRange ↔ ¬ repr.Fits ticks := by
  by_cases h : repr.Fits ticks <;> simp [ofTicks, h]

theorem round_exact_eq_some_iff {n d q : Int} (hd : 0 < d) :
    Rounding.exact.round n d hd = some q ↔ n = q * d := by
  constructor
  · intro h
    simp only [Rounding.round] at h
    split at h
    next rem =>
      cases Option.some.inj h
      exact (Int.ediv_mul_cancel_of_emod_eq_zero rem).symm
    next => contradiction
  · rintro rfl
    simp [Rounding.round, Int.ne_of_gt hd]

theorem round_exact_input {d q : Int} (hd : 0 < d) (mode : Rounding) :
    mode.round (q * d) d hd = some q := by
  cases mode <;> simp [Rounding.round, Int.ne_of_gt hd, Int.tdiv_eq_ediv,
    Int.dvd_mul_left]

theorem round_floor_bounds {n d q : Int} (hd : 0 < d)
    (h : Rounding.floor.round n d hd = some q) : q * d ≤ n ∧ n < q * d + d := by
  have eq : n / d = q := Option.some.inj h
  have remNonneg := Int.emod_nonneg n (Int.ne_of_gt hd)
  have remLt := Int.emod_lt_of_pos n hd
  have sum := Int.ediv_mul_add_emod n d
  rw [eq] at sum
  omega

theorem round_ceiling_bounds {n d q : Int} (hd : 0 < d)
    (h : Rounding.ceiling.round n d hd = some q) : q * d - d < n ∧ n ≤ q * d := by
  have remNonneg := Int.emod_nonneg n (Int.ne_of_gt hd)
  have remLt := Int.emod_lt_of_pos n hd
  have sum := Int.ediv_mul_add_emod n d
  simp only [Rounding.round, Option.some.injEq] at h
  split at h
  · rw [← h, Int.add_zero]
    omega
  · rw [← h, Int.add_mul, Int.one_mul]
    omega

theorem round_towardZero_bounds {n d q : Int} (hd : 0 < d)
    (h : Rounding.towardZero.round n d hd = some q) :
    (0 ≤ n → q * d ≤ n ∧ n < q * d + d) ∧
      (n < 0 → q * d - d < n ∧ n ≤ q * d) := by
  have eq : n.tdiv d = q := Option.some.inj h
  constructor
  · intro nonnegative
    exact round_floor_bounds hd (congrArg some ((Int.tdiv_eq_ediv_of_nonneg nonnegative).symm.trans eq))
  · intro negative
    apply round_ceiling_bounds hd
    simp only [Rounding.round, Option.some.injEq]
    simpa [Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hd, Int.dvd_iff_emod_eq_zero,
      Int.not_le.mpr negative] using eq

theorem quantize_eq_ok_iff {mode : Rounding} {n d : Int} (hd : 0 < d)
    {result : Value period repr} :
    quantize period repr mode n d hd = .ok result ↔ mode.round n d hd = some result.ticks := by
  unfold quantize
  split <;> simp_all [ofTicks_eq_ok_iff]

theorem quantize_eq_outOfRange_iff {mode : Rounding} {n d : Int} (hd : 0 < d) :
    quantize period repr mode n d hd = .error .outOfRange ↔
      ∃ q, mode.round n d hd = some q ∧ ¬ repr.Fits q := by
  unfold quantize
  split <;> simp_all [ofTicks_eq_outOfRange_iff]

theorem quantize_eq_precisionLoss_iff {mode : Rounding} {n d : Int} (hd : 0 < d) :
    quantize period repr mode n d hd = .error .precisionLoss ↔
      mode = .exact ∧ n % d ≠ 0 := by
  have never (q : Int) : ofTicks period repr q ≠ .error .precisionLoss := by
    unfold ofTicks
    split <;> simp
  cases mode <;> simp [quantize, Rounding.round, never]
  split <;> simp_all

theorem convert_exact_eq_ok_iff {value : Value period repr} {result : Value target targetRepr} :
    value.convert target targetRepr .exact = .ok result ↔ value.SameDuration result := by
  rw [Value.convert, quantize_eq_ok_iff, round_exact_eq_some_iff]
  simp only [Value.SameDuration, Value.scaled, Int.mul_assoc, Int.mul_comm period.denominator]

theorem compose_exact_eq_ok_iff {left : Value period repr} {right : Value other otherRepr}
    {result : Value target targetRepr} :
    left.compose right target targetRepr .exact = .ok result ↔
      (left.scaled * other.denominator + right.scaled * period.denominator) * target.denominator =
        result.scaled * (period.denominator * other.denominator) := by
  rw [Value.compose, quantize_eq_ok_iff, round_exact_eq_some_iff]
  have eq : result.ticks * (period.denominator * other.denominator * target.numerator) =
      result.scaled * (period.denominator * other.denominator) := by
    unfold Value.scaled
    ac_rfl
  rw [eq]

theorem compose_same_period (left right : Value period repr) (mode : Rounding) :
    left.compose right period repr mode = left.add right := by
  have sum :
      (left.scaled * period.denominator + right.scaled * period.denominator) * period.denominator =
        (left.ticks + right.ticks) * (period.denominator * period.denominator * period.numerator) := by
    simp only [Value.scaled, ← Int.add_mul]
    ac_rfl
  unfold Value.compose quantize Value.add
  rw [sum, round_exact_input]

theorem sameDuration_trans {left : Value period repr} {middle : Value other otherRepr}
    {right : Value target targetRepr} (first : left.SameDuration middle)
    (second : middle.SameDuration right) : left.SameDuration right := by
  unfold Value.SameDuration at *
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt other.denominator_pos)
  calc
    left.scaled * target.denominator * other.denominator =
        (left.scaled * other.denominator) * target.denominator := by ac_rfl
    _ = (middle.scaled * period.denominator) * target.denominator := by rw [first]
    _ = (middle.scaled * target.denominator) * period.denominator := by ac_rfl
    _ = (right.scaled * other.denominator) * period.denominator := by rw [second]
    _ = right.scaled * period.denominator * other.denominator := by ac_rfl

theorem add_assoc_of_success {a b c ab bc result : Value period repr}
    (hab : a.add b = .ok ab) (hbc : b.add c = .ok bc) (hleft : ab.add c = .ok result) :
    a.add bc = .ok result := by
  simp only [Value.add, ofTicks_eq_ok_iff] at *
  omega

end Silmaril.Proofs.Numeric.Duration.Fixed

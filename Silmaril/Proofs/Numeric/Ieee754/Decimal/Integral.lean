module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Conversion
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Arithmetic
import Silmaril.Numeric.Ieee754.DecimalLattice
import Mathlib.Tactic.Linarith

/-! # Exact delivery for integral rounding and IEEE remainder -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Decimal

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Decimal

variable {F : DecimalFormat}

private theorem positive_grid (n : Number) : 0 ≤ n.value :=
  mul_nonneg (Nat.cast_nonneg _) (power_positive _).le

private theorem deliver_fits (mode : RoundingMode) (p : NaNPolicy) (xs : List (Decimal F))
    (neg : Bool) (n : Number) (hn : F.Fits n) :
    let out := deliver mode p xs n.exponent (.num neg n.value)
    out.value.datum = .fin neg n.value ∧ out.value.exponent = n.exponent ∧
      out.flags = Flags.empty := by
  let out := deliver mode p xs n.exponent (.num neg n.value)
  obtain ⟨spec, hc⟩ := deliver_spec mode p xs n.exponent (.num neg n.value)
  rw [abs_of_nonneg (positive_grid n)] at spec
  obtain ⟨hd, hf⟩ := exact_of_fits F spec n hn rfl
  refine ⟨hd, ?_, hf⟩
  change out.value.exponent = n.exponent
  change Cohort n.exponent out at hc
  change out.value.datum = _ at hd
  change out.flags = _ at hf
  unfold Cohort at hc
  cases he : out.value <;> simp only [he, datum] at hd hc
  · have eq := (Std.Datum.fin.inj hd).2
    have dist := hc n hn eq.symm
    simp [hf, Flags.empty] at dist
    simp only [exponent]
    omega
  all_goals cases hd

private theorem integral_fits (mode : RoundingMode) (neg : Bool) (n : Number) (hn : F.Fits n) :
    ∃ m, F.Fits m ∧ m.exponent = max n.exponent 0 ∧
      m.value = Std.roundIntMag mode neg n.value := by
  by_cases h : 0 ≤ n.exponent
  · let k := n.coefficient * 10 ^ n.exponent.toNat
    have eq : n.value = (k : ℚ) := by simpa [k, power] using (scale n 0 h).symm
    refine ⟨n, hn, (max_eq_left h).symm, ?_⟩
    simp [eq, Std.roundIntMag]
  · let k := Std.roundIntMag mode neg n.value
    have bound : n.value ≤ (n.coefficient : ℚ) := by
      have hp := power_mono (show n.exponent ≤ 0 by omega)
      simpa [Number.value, power] using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n.coefficient)
    have small : k ≤ n.coefficient := by
      unfold k Std.roundIntMag
      split
      · exact (Nat.floor_le_ceil _).trans (Nat.ceil_le.mpr bound)
      · exact Nat.ceil_le.mpr bound
    have hz : F.qmin ≤ 0 ∧ 0 ≤ F.qmax := by cases F <;> decide +kernel
    exact ⟨⟨k, 0⟩, ⟨⟨small.trans_lt hn.1.1, hz.1⟩, hz.2⟩,
      (max_eq_right (show n.exponent ≤ 0 by omega)).symm, by simp [Number.value, power, k]⟩

theorem integral_spec (mode : RoundingMode) (signal : Bool) (x : Decimal F) (p : Policy) :
    let (e, changed) := Std.exactRoundToIntegral mode x.datum
    ExactDelivery p.nan [x] (max x.exponent 0) (signal && changed) e
      (roundToIntegralWith mode signal x p) := by
  cases x with
  | finite neg n h =>
    obtain ⟨m, hm, he, hv⟩ := integral_fits mode neg n h
    obtain ⟨hd, hq, hf⟩ := deliver_fits mode p.nan [.finite neg n h] neg m hm
    simp only [he, hv] at hd hq hf
    simp [roundToIntegralWith, Std.exactRoundToIntegral, Std.nanOutcome, Std.Datum.isNaN,
      datum, exponent, ExactDelivery, hf, Flags.empty]
    exact ⟨hd, hq⟩
  | inf neg => cases signal <;> rfl
  | nan neg s diag =>
    have spec := deliver_spec .nearestTiesToEven p.nan [Decimal.nan neg s diag] 0 (.nan s)
    cases signal <;> cases s <;> exact spec

-- The residual is no larger than either operand. For the dividend bound,
-- use the fact that zero is itself a candidate integer.
private theorem nearest_bounds (x : ℚ) (hx : 0 ≤ x) (neg : Bool) :
    let r : ℚ := Std.roundIntMag .nearestTiesToEven neg x
    |x - r| ≤ x ∧ |x - r| ≤ 1 := by
  let d : ℚ := ⌊x⌋₊
  let u : ℚ := ⌈x⌉₊
  have hd : d ≤ x := Nat.floor_le hx
  have hd' : x < d + 1 := Nat.lt_floor_add_one x
  have hp : 0 ≤ d := Nat.cast_nonneg _
  have hu : x ≤ u := Nat.le_ceil x
  dsimp only
  unfold Std.roundIntMag
  split
  · change |x - d| ≤ x ∧ |x - d| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hd)]
    constructor <;> linarith
  · rename_i h
    have closer : u - x ≤ x - d := by
      by_contra! lt
      exact h (ite_eq_left lt)
    change |x - u| ≤ x ∧ |x - u| ≤ 1
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    constructor <;> linarith

private def quotient (q : ℚ) : Int :=
  (Std.signed (decide (q < 0)) (Std.roundIntMag .nearestTiesToEven (decide (q < 0)) |q|)).floor

private theorem quotient_bounds (q : ℚ) :
    |q - quotient q| ≤ |q| ∧ |q - quotient q| ≤ 1 := by
  let k := Std.roundIntMag .nearestTiesToEven (decide (q < 0)) |q|
  have eq : |q - quotient q| = |(|q| - (k : ℚ))| := by
    change |q - (Std.signed (decide (q < 0)) k).floor| = _
    by_cases h : q < 0
    · simp only [Std.signed, decide_eq_true h, ↓reduceIte, abs_of_neg h]
      rw [show (-(k : ℚ)).floor = -(k : Int) by
        rw [← Int.cast_natCast, ← Int.cast_neg, Rat.floor_intCast], Int.cast_neg, Int.cast_natCast,
        ← abs_neg (q - -(k : ℚ))]
      congr 1
      ring
    · simp [Std.signed, h, abs_of_nonneg (le_of_not_gt h)]
      rw [← Int.cast_natCast, Rat.floor_intCast]
  rw [eq]
  exact nearest_bounds |q| (abs_nonneg _) _

private theorem residual_bounds (x y : ℚ) (hy : y ≠ 0) :
    let r := x - y * quotient (x / y)
    |r| ≤ |x| ∧ |r| ≤ |y| := by
  obtain ⟨hx, h1⟩ := quotient_bounds (x / y)
  dsimp only
  rw [show x - y * quotient (x / y) = y * (x / y - quotient (x / y)) by
    rw [mul_sub, mul_div_cancel₀ _ hy], abs_mul]
  constructor
  · calc
      _ ≤ |y| * |x / y| := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = |x| := by rw [← abs_mul, mul_div_cancel₀ _ hy]
  · simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg y)

private theorem signed_scale (b : Bool) (n : Number) (q : Int) (h : q ≤ n.exponent) :
    ∃ i : Int, Std.signed b n.value = i * power q := by
  rw [← scale n q h]
  let k := n.coefficient * 10 ^ (n.exponent - q).toNat
  cases b
  · exact ⟨k, by simp [Std.signed, k]⟩
  · exact ⟨-(k : Int), by simp [Std.signed, k]⟩

private theorem abs_signed (b : Bool) (n : Number) : |Std.signed b n.value| = n.value := by
  cases b <;> simp [Std.signed, abs_of_nonneg (positive_grid n)]

private theorem rem_fits (a b : Bool) (m n : Number) (hm : F.Fits m) (hn : F.Fits n)
    (nz : n.value ≠ 0) :
    let x := Std.signed a m.value
    let y := Std.signed b n.value
    ∃ t, F.Fits t ∧ t.exponent = min m.exponent n.exponent ∧
      t.value = |x - y * quotient (x / y)| := by
  let x := Std.signed a m.value
  let y := Std.signed b n.value
  let k := quotient (x / y)
  let q := min m.exponent n.exponent
  obtain ⟨i, hi⟩ := signed_scale a m q (min_le_left _ _)
  obtain ⟨j, hj⟩ := signed_scale b n q (min_le_right _ _)
  have hy : y ≠ 0 := abs_ne_zero.mp (by rwa [abs_signed])
  obtain ⟨bm, bn⟩ := residual_bounds x y hy
  let c := (i - j * k).natAbs
  have eq : (c : ℚ) * power q = |x - y * k| := by
    have e : x - y * k = ((i - j * k : Int) : ℚ) * power q := by
      dsimp only [x, y]
      rw [hi, hj, Int.cast_sub, Int.cast_mul]
      ring
    rw [e, abs_mul, abs_of_pos (power_positive q), ← Int.cast_abs]
    simp [c]
  have bound (l : Number) (hl : F.Fits l) (he : q = l.exponent)
      (h : |x - y * k| ≤ l.value) : c < F.limit := by
    rw [← eq, he, Number.value] at h
    have le := (mul_le_mul_iff_left₀ (power_positive _)).mp h
    exact (show c ≤ l.coefficient by exact_mod_cast le).trans_lt hl.1.1
  have small : c < F.limit := by
    rcases le_total m.exponent n.exponent with h | h
    · exact bound m hm (min_eq_left h) (bm.trans_eq (abs_signed a m))
    · exact bound n hn (min_eq_right h) (bn.trans_eq (abs_signed b n))
  exact ⟨⟨c, q⟩, ⟨⟨small, le_min hm.1.2 hn.1.2⟩, (min_le_left _ _).trans hm.2⟩, rfl, eq⟩

private theorem rem_representable (x y : Decimal F) (s : Bool) (v : ℚ)
    (h : Std.exactRem x.datum y.datum = .num s v) :
    ∃ n, F.Fits n ∧ n.exponent = remExponent x y ∧ n.value = v := by
  cases x <;> cases y <;>
    simp [datum, Std.exactRem, Std.nanOutcome, Std.Datum.isNaN] at h
  · rename_i a m hm b n hn
    by_cases nz : n.value = 0
    · simp [nz] at h
    rw [ite_eq_right nz] at h
    let r := Std.signed a m.value -
      Std.signed b n.value * quotient (Std.signed a m.value / Std.signed b n.value)
    change Std.ofSigned r a = .num s v at h
    have eq : |r| = v := by
      unfold Std.ofSigned at h
      split at h <;> simp_all
    obtain ⟨t, ht, he, hv⟩ := rem_fits a b m n hm hn nz
    exact ⟨t, ht, he, hv.trans eq⟩
  · rename_i a m hm b
    exact ⟨m, hm, rfl, h.2⟩

theorem remainder_spec (x y : Decimal F) (p : Policy) :
    ExactDelivery p.nan [x, y] (remExponent x y) false (Std.exactRem x.datum y.datum)
      (remainderWith x y p) := by
  unfold remainderWith
  cases h : Std.exactRem x.datum y.datum with
  | inf | nan => simp only [ExactDelivery]; exact deliver_spec _ _ _ _ _
  | num neg v =>
    obtain ⟨n, hn, he, hv⟩ := rem_representable x y neg v h
    rw [← he, ← hv]
    exact deliver_fits _ _ _ _ n hn

end Silmaril.Proofs.Numeric.Ieee754.Decimal

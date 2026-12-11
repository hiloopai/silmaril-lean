module

public import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Ieee754.Integers.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Mathlib.Tactic.Linarith

/-! Exact delivery of same-format integral results. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Integral

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {F : Interchange}

/-- A value with a nonnegative quantum exponent is already integral.
Otherwise even its ceiling fits inside the exact integer radius. -/
private theorem integral_fits (mode : RoundingMode) (s : Bool) {m : ℚ}
    (he : F.fmt.prec ≤ F.fmt.emax) (hr : F.fmt.grid.Rep m) (hm : m ≤ F.fmt.maxFinite) :
    F.fmt.IntegerExact (roundIntMag mode s m) := by
  obtain ⟨k, e, hk, ha, hval⟩ := hr
  by_cases h : 0 ≤ e
  · have hm' : m = (↑(k * 2 ^ e.toNat : ℕ) : ℚ) := by
      rw [hval, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg h]
    have hi : (roundIntMag mode s m : ℚ) = m := by
      rw [hm']
      simp only [roundIntMag, Nat.floor_natCast, Nat.ceil_natCast, ite_self]
    change F.fmt.grid.Rep (roundIntMag mode s m : ℚ) ∧ (roundIntMag mode s m : ℚ) ≤ _
    rw [hi]
    exact ⟨⟨k, e, hk, ha, hval⟩, hm⟩
  · have hp : (2 : ℚ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (le_of_not_ge h)
    have hmk : m ≤ (k : ℚ) := by
      rw [hval]
      exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (mul_one _)
    apply F.fmt.integerExact_of_le he
    change roundIntMag mode s m ≤ 2 ^ F.fmt.prec
    apply le_trans _ hk.le
    unfold roundIntMag
    split_ifs
    · exact (Nat.floor_le_ceil _).trans (Nat.ceil_le.mpr hmk)
    · exact Nat.ceil_le.mpr hmk

theorem roundToIntegralWith_fin (mode : RoundingMode) (exact : Bool)
    (he : F.fmt.prec ≤ F.fmt.emax) {x : Binary F} {s : Bool} {m : ℚ} (hx : x.datum = .fin s m) :
    let n := roundIntMag mode s m
    let r := Binary.roundToIntegralWith mode exact x
    r.value.datum = .fin s n ∧ r.flags = { inexact := exact && decide ((n : ℚ) ≠ m) } := by
  obtain ⟨hr, hm⟩ := Precision.datum_finite hx
  have hf := integral_fits mode s he hr hm
  have h := Binary.deliver_num_exact mode s hf.1 hf.2
  simp only [Int.natAbs_natCast] at h
  simp only [Binary.roundToIntegralWith, hx]
  change (Binary.deliver F mode (.num s (roundIntMag mode s m))).value.datum = _ ∧ _
  refine ⟨h.1, ?_⟩
  simp [exactRoundToIntegral, nanOutcome, Datum.isNaN, h.2]

private theorem nearest_int (neg : Bool) {x : ℚ} (hx : 0 ≤ x) :
    let k : ℚ := roundIntMag .nearestTiesToEven neg x
    |k - x| ≤ 1 / 2 ∧ |k - x| ≤ x := by
  let d := (⌊x⌋₊ : ℚ)
  let u := (⌈x⌉₊ : ℚ)
  have hd : d ≤ x := Nat.floor_le hx
  have hu : x ≤ u := Nat.le_ceil x
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hgap : u ≤ d + 1 := by
    unfold u d
    exact_mod_cast Nat.ceil_le_floor_add_one x
  have h : (roundIntMag .nearestTiesToEven neg x : ℚ) =
      pick .nearestTiesToEven neg (⌊x⌋₊ % 2 = 0) x d u := by
    unfold roundIntMag
    split_ifs with he
    · exact he.symm
    · rcases pickBy_cases .nearestTiesToEven neg (x - d < u - x) (u - x < x - d)
        (⌊x⌋₊ % 2 = 0) d u with he' | he'
      · exact (he he').elim
      · exact he'.symm
  simp only [h, pick, pickBy]
  split_ifs <;> rw [abs_le, abs_le] <;> constructor <;> constructor <;> linarith

private theorem abs_signed (s : Bool) (x : ℚ) : |Std.signed s x| = |x| := by
  cases s <;> simp [Std.signed]

private def quotient (q : ℚ) : ℤ :=
  (Std.signed (decide (q < 0)) (roundIntMag .nearestTiesToEven (decide (q < 0)) |q|)).floor

private theorem quotient_bounds (q : ℚ) : |q - (quotient q : ℚ)| ≤ 1 / 2 ∧
    |q - (quotient q : ℚ)| ≤ |q| := by
  let s := decide (q < 0)
  let n := roundIntMag .nearestTiesToEven s |q|
  have hk : (quotient q : ℚ) = Std.signed s n := by
    change (((Std.signed s n).floor : ℤ) : ℚ) = _
    change (↑⌊Std.signed s n⌋ : ℚ) = _
    cases s <;> simp [Std.signed, Int.floor_neg]
  have hq : Std.signed s |q| = q := by
    by_cases h : q < 0
    · simp [Std.signed, s, h, abs_of_neg h]
    · simp [Std.signed, s, h, abs_of_nonneg (le_of_not_gt h)]
  have he : |q - (quotient q : ℚ)| = |(n : ℚ) - abs q| := by
    rw [hk, abs_sub_comm]
    exact (congrArg (fun z => |Std.signed s n - z|) hq.symm).trans
      (Precision.signed_error s |q| n)
  rw [he]
  exact nearest_int s (abs_nonneg q)

private theorem residual_bounds (x y : ℚ) (hy : y ≠ 0) :
    let v := x - y * (quotient (x / y) : ℚ)
    |v| ≤ |y| / 2 ∧ |v| ≤ |x| := by
  have he : x - y * (quotient (x / y) : ℚ) = y * (x / y - quotient (x / y)) := by
    rw [mul_sub, mul_div_cancel₀ x hy]
  obtain ⟨hd, hx⟩ := quotient_bounds (x / y)
  simp only [he, abs_mul]
  constructor
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd (abs_nonneg y)
  · rw [abs_div] at hx
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg y)).trans_eq
      (mul_div_cancel₀ _ (abs_ne_zero.mpr hy))

private theorem common_quantum (s : Bool) (k : ℕ) {a e : ℤ} (ha : e ≤ a) :
    ∃ n : ℤ, Std.signed s (k * (2 : ℚ) ^ a) = (n : ℚ) * 2 ^ e := by
  have h : (2 : ℚ) ^ a = (2 : ℚ) ^ (a - e).toNat * 2 ^ e := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr ha),
      ← zpow_add₀ (by norm_num), sub_add_cancel]
  use (if s then -(k : ℤ) else k) * 2 ^ (a - e).toNat
  cases s <;> simp [Std.signed, h, mul_assoc]

/-- A remainder is an integer multiple of the finer input quantum. Its
magnitude is bounded by each input, so its coefficient fits the precision. -/
private theorem residual_rep (a b : Bool) {m n : ℚ} (k : ℤ)
    (hm : F.fmt.grid.Rep m) (hn : F.fmt.grid.Rep n)
    (hl : |Std.signed a m - Std.signed b n * k| ≤ m)
    (hu : |Std.signed a m - Std.signed b n * k| ≤ n) :
    F.fmt.grid.Rep |Std.signed a m - Std.signed b n * k| := by
  obtain ⟨i, p, hi, hp, rfl⟩ := hm
  obtain ⟨j, q, hj, hq, rfl⟩ := hn
  let e := min p q
  obtain ⟨u, he₁⟩ := common_quantum a i (min_le_left p q)
  obtain ⟨v, he₂⟩ := common_quantum b j (min_le_right p q)
  let z := u - v * k
  have hr : |Std.signed a (i * 2 ^ p) - Std.signed b (j * 2 ^ q) * k| =
      (z.natAbs : ℚ) * 2 ^ e := by
    rw [he₁, he₂, mul_right_comm (v : ℚ), ← sub_mul, abs_mul]
    simp [z, e, abs_of_nonneg (by positivity : 0 ≤ (2 : ℚ) ^ min p q)]
  rw [hr] at hl hu ⊢
  rcases le_total p q with h | h
  · simp only [e, min_eq_left h] at hl ⊢
    have hh : z.natAbs ≤ i := by
      exact_mod_cast (le_of_mul_le_mul_right hl (by positivity))
    exact ⟨_, p, hh.trans_lt hi, hp, rfl⟩
  · simp only [e, min_eq_right h] at hu ⊢
    have hh : z.natAbs ≤ j := by
      exact_mod_cast (le_of_mul_le_mul_right hu (by positivity))
    exact ⟨_, q, hh.trans_lt hj, hq, rfl⟩

theorem remainder_fin {x y : Binary F} {a b : Bool} {m n : ℚ}
    (hx : x.datum = .fin a m) (hy : y.datum = .fin b n) (hn : n ≠ 0) :
    ∃ s r, exactRem x.datum y.datum = .num s r ∧
      (Binary.remainder x y).datum = .fin s r ∧ (Binary.remainderResult x y).flags = {} ∧
      (r = 0 → s = a) ∧ r ≤ n / 2 := by
  obtain ⟨hm, hm'⟩ := Precision.datum_finite hx
  obtain ⟨hnr, _⟩ := Precision.datum_finite hy
  let u := Std.signed a m
  let w := Std.signed b n
  let k := quotient (u / w)
  let v := u - w * k
  let s := if v = 0 then a else decide (v < 0)
  have hw : w ≠ 0 := by cases b <;> simp [w, Std.signed, hn]
  have hb := residual_bounds u w hw
  change |v| ≤ |w| / 2 ∧ |v| ≤ |u| at hb
  simp only [w, u, abs_signed, abs_of_nonneg (Grid.rep_nonneg hm),
    abs_of_nonneg (Grid.rep_nonneg hnr)] at hb
  have hr := residual_rep a b k hm hnr hb.2 (hb.1.trans (half_le_self (Grid.rep_nonneg hnr)))
  have he : exactRem x.datum y.datum = .num s |v| := by
    rw [hx, hy]
    change (if n = 0 then Exact.nan true else ofSigned v a) = _
    rw [ite_eq_right hn]
    by_cases h : v = 0 <;> simp [ofSigned, s, h]
  have hd := Binary.deliver_num_exact .nearestTiesToEven s hr (hb.2.trans hm')
  refine ⟨s, |v|, he, ?_, ?_, ?_, hb.1⟩
  · rw [Binary.remainder, Binary.remainderResult, he]; exact hd.1
  · rw [Binary.remainderResult, he]; exact hd.2
  · intro hz; simp [s, abs_eq_zero.mp hz]

end Silmaril.Proofs.Numeric.Ieee754.Integral

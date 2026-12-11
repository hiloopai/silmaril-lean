module

public import Silmaril.Numeric.Expansion.Filter.Packed.Defs
import Silmaril.Numeric.Expansion.Filter.Thms
import Silmaril.Numeric.Ieee754.Binary64Signs
import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Numeric.Ieee754.Std.CoreBridge
import Silmaril.Numeric.Ieee754.MaximumCorrectness
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Expansion.Filter.Packed

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Conformance
open Silmaril.Numeric.Expansion.Filter Silmaril.Numeric.Expansion.Filter.Packed

private theorem core_value {x : Binary64} (hx : Finite x) :
    (core x).toRat? = some (value x) := by
  rw [F64.toRat?_eq_std]
  change Std.CoreBridge.datumValue? x.datum = _
  obtain ⟨s, m, h⟩ := (finite_iff x).mp hx
  simp [value, h, Std.CoreBridge.datumValue?]

private theorem zero_value {x : Binary64} (hx : Zero x) : Finite x ∧ value x = 0 := by
  have hf : Finite x := by
    change x.fields.exp ≠ 2047
    rw [hx.1]
    decide
  refine ⟨hf, ?_⟩
  rw [value_index x hf]
  simp [index, significand, hx.1, hx.2, withSign]

private theorem magnitude_fields (x : Binary64) :
    (magnitude x).fields = { x.fields with sign := false } := by
  have h : (magnitude x).bits.toNat = x.bits.toNat % 2 ^ 63 :=
    Binary64Signs.magnitudeBits_toNat (core x).bits
  unfold Binary.fields
  rw [h]
  let n := x.bits.toNat
  change Std.Fields.mk ((n % 2 ^ 63).testBit 63) (n % 2 ^ 63 / 2 ^ 52 % 2 ^ 11)
    (n % 2 ^ 63 % 2 ^ 52) = ⟨false, n / 2 ^ 52 % 2 ^ 11, n % 2 ^ 52⟩
  have he : n % 2 ^ 63 / 2 ^ 52 = n / 2 ^ 52 % 2 ^ 11 :=
    Nat.mod_mul_right_div_self n (2 ^ 52) (2 ^ 11)
  rw [Nat.testBit_lt_two_pow (Nat.mod_lt _ (by decide)), he, Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 52 ∣ 2 ^ 63)]

private theorem magnitude_spec {x : Binary64} (hx : Finite x) :
    Finite (magnitude x) ∧ value (magnitude x) = |value x| := by
  have hf : Finite (magnitude x) := by simpa only [Silmaril.Numeric.Expansion.Filter.Finite,
    magnitude_fields] using hx
  refine ⟨hf, ?_⟩
  rw [value_index _ hf, value_index _ hx, abs_mul, abs_of_pos (step_pos _ _)]
  simp only [index, significand, shift, magnitude_fields, withSign, Bool.false_eq_true, ↓reduceIte]
  cases x.fields.sign <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
      abs_neg, Nat.abs_cast]

theorem compare_magnitude {t c : Binary64} (ht : Finite t) (hc : Finite c) :
    (core t).lessThan (core (magnitude c)) = true ↔ value t < |value c| := by
  obtain ⟨hm, he⟩ := magnitude_spec hc
  rw [F64.lessThan_iff_of_toRat (core_value ht) (core_value hm), he]

theorem signed_value {x : Binary64} (hx : Finite x) :
    value x = if x.fields.sign then -|value x| else |value x| := by
  rw [value_index _ hx, abs_mul, abs_of_pos (step_pos _ _)]
  unfold index withSign
  cases x.fields.sign <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
      abs_neg, Nat.abs_cast, neg_mul]

private theorem normal_min {x : Binary64} (hx : Normal x) :
    (2 : ℚ) ^ (-1022 : ℤ) ≤ |value x| := by
  rw [value_index x hx.1, abs_mul, abs_of_pos (step_pos _ _)]
  have hm : 2 ^ 52 ≤ significand x := by
    rw [significand, ite_eq_right hx.2]
    exact Nat.le_add_right _ _
  have hi : 2 ^ 52 ≤ significand x <<< shift x := by
    rw [Nat.shiftLeft_eq]
    exact hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb : (2 : ℚ) ^ 52 ≤ |(index x : ℚ)| := by
    have hi' : (2 : ℚ) ^ 52 ≤ ↑(significand x <<< shift x) := by exact_mod_cast hi
    unfold index withSign
    split <;> simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using hi'
  calc
    _ = 2 ^ 52 * step .binary64 0 := by decide +kernel
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (step_pos _ _).le

/-- RNE packs infinity on exponent overflow. A finite output discharges the
range premise of the core-to-IEEE rounding bridge without recomputing the operation. -/
private theorem fits (z : Float.Model.UnpackedFloat) {r : ℚ}
    (h : (⟨UInt64.ofBitVec (Rounding.packNormalized .binary64 .nearestTiesToEven z)⟩ : F64).toRat?
      = some r) : NoExponentOverflow .binary64 z := by
  cases z with
  | finite s m e he =>
    by_contra hn
    unfold NoExponentOverflow at hn
    rw [← F64.value?_unpack_bits] at h
    change value? (Float.Model.UnpackedFloat.unpack .binary64
      (Rounding.packNormalized .binary64 .nearestTiesToEven (.finite s m e he))) = _ at h
    rw [unpack_packNormalized_overflow _ _ _ _ _ _ (by omega)] at h
    simp [Rounding.overflowToInfinity, value?] at h
  | zero _ | infinity _ | notANumber => trivial

private theorem normal_close {q r : ℚ}
    (he : r = Std.signed (decide (q < 0))
      (Precision.nearest Std.Interchange.binary64.fmt (decide (q < 0)) |q|))
    (hr : (2 : ℚ) ^ (-1022 : ℤ) ≤ |r|) : Close q r := by
  let f := Std.Interchange.binary64.fmt
  let s := decide (q < 0)
  have hq : Std.signed s |q| = q := by
    by_cases h : q < 0
    · simp [Std.signed, s, h, abs_of_neg h]
    · simp [Std.signed, s, h, abs_of_nonneg (le_of_not_gt h)]
  have herr : |q - r| = |Precision.nearest f s |q| - abs q| := by
    rw [abs_sub_comm, he]
    exact (congrArg (fun a => |Std.signed s (Precision.nearest f s |q|) - a|) hq.symm).trans
      (Precision.signed_error _ _ _)
  have hm := f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven s (abs_nonneg q)
  by_cases hn : (2 : ℚ) ^ f.emin ≤ |q|
  · have h : |q - r| ≤ |q| * u := herr.le.trans (Precision.normal_error (f := f) hn hm)
    have ht := abs_sub_abs_le_abs_sub q r
    norm_num [Close, v, u] at h ⊢
    linarith only [ht, h]
  · have h : |q - r| ≤ (2 : ℚ) ^ (-1075 : ℤ) :=
      herr.le.trans (Precision.subnormal_error (f := f) (abs_nonneg q) (lt_of_not_ge hn) hm)
    calc
      _ ≤ (2 : ℚ) ^ (-1075 : ℤ) := h
      _ ≤ v * 2 ^ (-1022 : ℤ) := by decide +kernel
      _ ≤ v * |r| := mul_le_mul_of_nonneg_left hr (by decide +kernel)

private theorem packed_close (z : Float.Model.UnpackedFloat) {q : ℚ} (hz : value? z = some q)
    {r : Binary64}
    (he : core r = ⟨UInt64.ofBitVec (Rounding.packRounded .binary64 .nearestTiesToEven z)⟩)
    (hr : Normal r) : Close q (value r) := by
  have h := core_value hr.1
  rw [he] at h
  have hfit := fits (Rounding.roundUnpacked .binary64 .nearestTiesToEven z) h
  exact normal_close (Option.some.inj (h.symm.trans
    (F64.packRounded_toRat? .nearestTiesToEven z hz hfit))) (normal_min hr)

private theorem unpack_value {x : Binary64} (hx : Finite x) :
    value? (core x).model.unpack = some (value x) :=
  (value?_model_unpack64 _).trans (core_value hx)

theorem sub_spec {x y r : Binary64} (hx : Finite x) (hy : Finite y) (h : sub? x y = some r) :
    Finite r ∧ Close (value x - value y) (value r) := by
  simp only [sub?] at h
  split_ifs at h with hg
  cases h
  rcases hg with hn | ⟨hz, he⟩
  · refine ⟨hn.1, packed_close _ (value?_subExact .nearestTiesToEven
      (unpack_value hx) (unpack_value hy)) ?_ hn⟩
    exact (F64.subWith_rne _ _).symm
  · obtain ⟨hf, hv⟩ := zero_value hz
    have eq := (F64.equal_iff_of_toRat (core_value hx) (core_value hy)).mp he
    exact ⟨hf, by simp [Close, eq, hv]⟩

theorem mul_spec {x y r : Binary64} (hx : Finite x) (hy : Finite y) (h : mul? x y = some r) :
    Finite r ∧ Close (value x * value y) (value r) := by
  simp only [mul?] at h
  split_ifs at h with hg
  cases h
  rcases hg with hn | ⟨hz, he⟩
  · refine ⟨hn.1, packed_close _ (value?_mulExact (unpack_value hx) (unpack_value hy)) ?_ hn⟩
    exact (F64.mulWith_rne _ _).symm
  · obtain ⟨hf, hv⟩ := zero_value hz
    rcases he with he | he <;> exact ⟨hf, by simp [Close, (zero_value he).2, hv]⟩

theorem sumAbs_spec {x y r : Binary64} (hx : Finite x) (hy : Finite y) (h : sumAbs? x y = some r) :
    Finite r ∧ Close (|value x| + |value y|) (value r) := by
  simp only [sumAbs?] at h
  split_ifs at h with hn
  cases h
  obtain ⟨hx', ex⟩ := magnitude_spec hx
  obtain ⟨hy', ey⟩ := magnitude_spec hy
  rw [← ex, ← ey]
  refine ⟨hn.1, packed_close _ (value?_addExact .nearestTiesToEven
    (unpack_value hx') (unpack_value hy')) ?_ hn⟩
  exact (F64.addWith_rne _ _).symm

end Silmaril.Proofs.Numeric.Expansion.Filter.Packed

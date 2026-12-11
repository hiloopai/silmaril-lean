module

public import Silmaril.Numeric.Expansion.Linear.Scale.Defs
public import Silmaril.Numeric.Expansion.Integration.Packed.Thms
import Silmaril.Numeric.EFT.Add.Thms
import Silmaril.Numeric.EFT.Product.Fused.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Mathlib.Tactic.Linarith

/-! Grid comparisons for the carry and the emitted rounding errors. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed Silmaril.Numeric.Expansion.Linear.Scale
open EFT.Product (Multiple)

abbrev Q (e : ℤ) : ℚ := 2 ^ e
abbrev fmt := Std.Interchange.binary64.fmt

theorem positive (e : ℤ) : 0 < Q e := by unfold Q; positivity

theorem mono {e d : ℤ} (h : e ≤ d) : Q e ≤ Q d := zpow_le_zpow_right₀ (by norm_num) h

theorem shift (e d : ℤ) : Q (e + d) = Q e * Q d := zpow_add₀ (by norm_num) _ _

theorem twice (e : ℤ) : Q (e + 1) = 2 * Q e := by rw [shift]; norm_num [Q, mul_comm]

variable {x y a : Binary64} {p : Pair Binary64} {s t r : ℚ} {e d : ℤ}

theorem grid (x : Binary64) : fmt.grid.Rep |val x| := by
  unfold val Filter.value
  split
  · rename_i s m hd
    have h := (Precision.datum_finite hd).1
    cases s <;> simpa [Std.signed, abs_of_nonneg (Std.Grid.rep_nonneg h)] using h
  · simpa using fmt.grid.rep_zero (K := ℚ)

theorem add_multiple (hs : Multiple e s) (ht : Multiple e t) : Multiple e (s + t) := by
  obtain ⟨m, rfl⟩ := hs
  obtain ⟨n, rfl⟩ := ht
  exact ⟨m + n, by simp [add_mul]⟩

theorem pair_multiple (h : Settled s p) (hs : Multiple e s) :
    Multiple e (val p.hi) ∧ Multiple e (val p.lo) := by
  have hh := rounded_multiple h.rounded hs
  refine ⟨hh, ?_⟩
  rw [h.tail]
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := hh
  exact ⟨m - n, by simp [hm, hn, sub_mul]⟩

private theorem aligned (h : Settled s p) : Multiple (-1074) s := by
  have hm := EFT.Product.Fused.sum_multiple (grid p.hi) (grid p.lo)
  rw [h.tail, add_sub_cancel] at hm
  exact hm

private theorem abs_multiple (h : Multiple e s) : Multiple e |s| := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨|k|, by rw [Int.cast_abs, abs_mul, abs_of_pos (positive e)]⟩

theorem fits_grid (hm : Multiple e s) (he : -1074 ≤ e)
    (hb : |s| ≤ Q 53 * Q e) : fmt.grid.Rep |s| := by
  obtain ⟨k, rfl⟩ := hm
  have ha : |(k : ℚ)| = k.natAbs := by simp
  rw [abs_mul, abs_of_pos (positive e), ha] at hb ⊢
  have hk : (k.natAbs : ℚ) ≤ 2 ^ (53 : ℕ) := le_of_mul_le_mul_right hb (positive e)
  apply fmt.grid.rep_mul fmt.one_le_prec (show k.natAbs ≤ 2 ^ 53 by exact_mod_cast hk)
  simpa [Std.Grid.Admits, Std.BinFormat.grid] using (show fmt.qmin ≤ e from he)

theorem width (x : Binary64) : |val x| < Q 53 * Q (bands.low x) := by
  by_cases hz : val x = 0
  · rw [hz, abs_zero]; exact mul_pos (positive _) (positive _)
  obtain ⟨m, e, hm, _, hv⟩ := grid x
  have he : e ≤ bands.low x := by
    apply (multiple_iff hz).mp
    change Multiple e (val x)
    rcases le_total 0 (val x) with h | h
    · exact ⟨m, by simpa [abs_of_nonneg h] using hv⟩
    · exact ⟨-(m : ℤ), by simp [← hv, abs_of_nonpos h]⟩
  change m < 2 ^ 53 at hm
  have hm' : (m : ℚ) < 2 ^ (53 : ℕ) := by exact_mod_cast hm
  rw [hv]
  exact (mul_lt_mul_of_pos_right hm' (positive e)).trans_le
    (mul_le_mul_of_nonneg_left (mono he) (positive 53).le)

/-- A comparison value may exceed the finite range. Only grid membership matters. -/
theorem scaled_grid (hx : val x ≠ 0) (h : Settled (val x * val a) p)
    (he : bands.low x ≤ e) : fmt.grid.Rep (Q e * |val a|) := by
  by_cases ha : val a = 0
  · simpa [ha] using fmt.grid.rep_zero (K := ℚ)
  have hl := (product_multiple_iff hx ha).mp (aligned h)
  obtain ⟨k, hk⟩ := abs_multiple ((multiple_iff ha).2 le_rfl)
  have hb : 0 ≤ Q e * |val a| := mul_nonneg (positive _).le (abs_nonneg _)
  rw [← abs_of_nonneg hb]
  apply fits_grid (e := e + bands.low a) _ (by omega)
  · rw [abs_of_nonneg hb, shift, mul_left_comm (Q 53)]
    exact mul_le_mul_of_nonneg_left (width a).le (positive _).le
  · refine ⟨k, ?_⟩
    change |val a| = _ at hk
    rw [hk, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring

theorem upper (h : Settled s p) (hc : fmt.grid.Rep t) (hu : |s| ≤ t) : |val p.hi| ≤ t := by
  have hn := Precision.nearest_le h.rounded.mag hc
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hn
  linarith [le_abs_self (|val p.hi| - |s|)]

theorem lower (h : Settled s p) (hc : fmt.grid.Rep t) (hl : t ≤ |s|) : t ≤ |val p.hi| := by
  have hn := Precision.nearest_le h.rounded.mag hc
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hn
  linarith [neg_le_abs (|val p.hi| - |s|)]

theorem fixed (h : Settled s p) (hs : fmt.grid.Rep |s|) : val p.hi = s := by
  have hn := h.rounded.nearest hs
  rw [sub_self, abs_zero] at hn
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hn)).symm

theorem relative (h : Settled s p) : |val p.lo| ≤ |s| * Q (-53) := by
  rw [h.tail]
  rcases le_total (Q (-1022)) |s| with hn | ht
  · rw [h.rounded.dist, abs_sub_comm]
    exact Precision.normal_error (f := fmt) hn h.rounded.mag
  · have hr := fits_grid (aligned h) le_rfl (ht.trans (by decide +kernel))
    rw [fixed h hr, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg _) (positive _).le

theorem small_tail (h : Settled s p) (hs : |s| ≤ Q e * |val a|)
    (ha : |val a| < Q (d + 53)) : |val p.lo| < Q (e + d) := by
  calc
    _ ≤ |s| * Q (-53) := relative h
    _ ≤ Q e * |val a| * Q (-53) := mul_le_mul_of_nonneg_right hs (positive _).le
    _ < Q e * Q (d + 53) * Q (-53) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ha (positive _)) (positive _)
    _ = _ := by rw [← shift, ← shift]; congr 1; omega

theorem tail_le_right (h : Settled (val x + val y) p) : |val p.lo| ≤ |val y| := by
  rw [h.tail]
  simpa using h.rounded.nearest (grid x)

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale

module

public import Silmaril.Numeric.Expansion.Linear.FastSum.Defs
public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Defs
import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms
import Silmaril.Numeric.EFT.Add.Thms
import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

/-! The residual threshold uses the relative bound on finite sums and
comparison with a specific power of two on the unbounded rounding grid.
-/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.FastSum

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Linear Silmaril.Numeric.Expansion.Linear.FastSum
open Silmaril.Numeric.Expansion.Integration.Packed
open Silmaril.Numeric.Expansion.Integration.Packed.Linear

local notation "fmt" => Std.Interchange.binary64.fmt

variable {x y : Binary64} {r : Pair Binary64}

private theorem finite_of_nonzero (h : ops.val x ≠ 0) : Finite x :=
  normal_finite (xs := [x]) (by simp [Normal, h]) (by simp)

/-- Read the width from a grid representation. Removing trailing zeros
can only shorten the occupied interval. -/
private theorem word_bounds (hn : ops.val x ≠ 0) :
    bands.high x ≤ bands.low x + 53 ∧ (fmt).grid.Admits (bands.high x - 1 + 53) := by
  obtain ⟨n, k, hw, ha, he⟩ := (EFT.Add.value_spec (value_finite (finite_of_nonzero hn))).1
  have hl : k ≤ bands.low x := by
    apply (multiple_iff hn).mp
    rcases le_total 0 (ops.val x) with h | h
    · rw [abs_of_nonneg h] at he
      exact ⟨n, by simpa using he⟩
    · rw [abs_of_nonpos h] at he
      exact ⟨-(n : ℤ), by simp [← he]⟩
  have hh : bands.high x ≤ k + 53 := by
    apply (high_le_iff hn).mpr
    rw [he, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), mul_comm]
    have hn' : n < 2 ^ 53 := hw
    have hnq : (n : ℚ) < (2 : ℚ) ^ (53 : ℤ) := by exact_mod_cast hn'
    exact mul_lt_mul_of_pos_left hnq (by positivity)
  have hw' := (normal_shape fits (show Normal ops bands [x] by simp [Normal, hn])).2.1
  exact ⟨by omega, fun i hi => (ha i hi).trans (by omega)⟩

theorem binary64_width {xs : List Binary64} (hn : Normal ops bands xs) : Width bands 53 xs :=
  fun x hx => (word_bounds (hn.1 x hx)).1

private theorem threshold (hx : Finite x) (hy : Finite y)
    (h : (EFT.Add.Sum.mk r.hi r.lo).Exact (ops.val x + ops.val y)) :
    Threshold ops bands 53 (ops.val x + ops.val y) r.lo := by
  intro hl
  have hv := value_finite (finite_of_nonzero hl)
  have hb := h.tail_bound (value_finite hx) (value_finite hy) hv
  obtain ⟨v, _, hr, he⟩ := h
  have herr := Option.some.inj (hv.symm.trans he)
  let t := ops.val x + ops.val y
  let e := bands.high r.lo - 1
  have hge : (2 : ℚ) ^ (e + 53) ≤ |t| := by
    have ht : (2 : ℚ) ^ e ≤ |t| * 2 ^ (-53 : ℤ) := (tightHigh _ hl).trans hb
    rw [zpow_add₀ (by decide : (2 : ℚ) ≠ 0), ← le_div_iff₀ (by positivity)]
    simpa [div_eq_mul_inv, zpow_neg] using ht
  have hc : (fmt).grid.Rep ((2 : ℚ) ^ (e + 53)) :=
    ⟨1, e + 53, by decide, (word_bounds hl).2, by simp⟩
  have near := Precision.nearest_le hr.mag hc
  have hdist : |ops.val r.lo| = abs (|v| - |t|) := by rw [herr, hr.dist, abs_sub_comm]
  rw [← hdist, abs_of_nonpos (sub_nonpos.mpr hge)] at near
  exact le_sub_iff_add_le'.mp (by simpa using near)

theorem binary64_laws : Laws ops bands fastCore? 53 1 := by
  constructor
  · intro x y r h
    obtain ⟨hx, hy, he⟩ := sum_spec h
    obtain ⟨hh, hl, _⟩ := sumSeparated _ _ _ h
    exact ⟨sumExact _ _ _ h, hh, hl, fun hn => sum_gap h hn, threshold hx hy he⟩
  · intro x y r hm h
    have hc : fast? x y = some r := by
      rw [← call_eq_fast]
      exact call_iff.mpr ⟨hm, h⟩
    obtain ⟨hx, hy, _, _, he⟩ := fast_spec hc
    obtain ⟨hh, hl, hg⟩ := fastGaps _ _ _ hm h
    exact ⟨fastExact _ _ _ hm h, hh, hl, fun hn => (hg hn).2.1, threshold hx hy he⟩

end Silmaril.Proofs.Numeric.Expansion.Linear.FastSum

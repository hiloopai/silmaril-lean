module

public import Silmaril.Numeric.EFT.Add.Defs
import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Numeric.Ieee754.DoubleDouble.Thms
import Mathlib.Tactic.Linarith

/-! Cancellation and recovery on the binary grid with gradual underflow. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Add

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std Silmaril.Numeric.EFT.Add

variable {f : BinFormat} {a b x r : ℚ}

theorem near (hr : Rounded f x r) {c : ℚ} (hc : f.grid.Rep |c|) :
    |x - r| ≤ |x - c| := by
  rw [hr.dist, abs_sub_comm |x| |r|]
  exact (Precision.nearest_le hr.mag hc).trans
    ((abs_sub_comm |c| |x|).le.trans (abs_abs_sub_abs_le_abs_sub _ _))

theorem fixed (hr : Rounded f x r) (hx : f.grid.Rep |x|) : r = x := by
  have h := near hr hx
  rw [sub_self, abs_zero] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

theorem residual (ha : f.grid.Rep |a|) (hb : f.grid.Rep |b|)
    (hr : Rounded f (a + b) r) : f.grid.Rep |a + b - r| ∧ |a + b - r| ≤ |b| := by
  refine ⟨?_, by simpa using near hr ha⟩
  rw [hr.dist]
  exact DoubleDouble.sum_residual_rep f.one_le_prec ha hb hr.mag

/-- Write either sign with an integer coefficient on any finer lattice. -/
private theorem align {e q : ℤ} {n : ℕ} (hx : |x| = n * (2 : ℚ) ^ e) (hq : q ≤ e) :
    ∃ k : ℤ, x = k * (2 : ℚ) ^ q := by
  let m : ℤ := n * 2 ^ (e - q).toNat
  have hm : |x| = m * (2 : ℚ) ^ q := by
    rw [hx]
    unfold m
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 2
    omega
  rcases le_total 0 x with h | h
  · exact ⟨m, by rwa [abs_of_nonneg h] at hm⟩
  · rw [abs_of_nonpos h] at hm
    exact ⟨-m, by simp [← hm]⟩

private theorem fits {e q t : ℤ} {m n : ℕ}
    (ha : |a| = m * (2 : ℚ) ^ e) (hb : |b| = n * (2 : ℚ) ^ t)
    (hq : f.grid.Admits q) (he : q ≤ e) (ht : q ≤ t)
    (h : |a + b| ≤ (2 : ℚ) ^ f.prec * 2 ^ q) : f.grid.Rep |a + b| := by
  obtain ⟨i, rfl⟩ := align ha he
  obtain ⟨j, rfl⟩ := align hb ht
  have hp : 0 < (2 : ℚ) ^ q := by positivity
  have habs : |((i + j : ℤ) : ℚ)| = (i + j).natAbs := by simp
  rw [← add_mul, ← Int.cast_add, abs_mul, abs_of_pos hp, habs] at h ⊢
  exact f.grid.rep_mul f.one_le_prec (by exact_mod_cast le_of_mul_le_mul_right h hp) hq

/-- Signed cancellation (Sterbenz). The smaller exponent suffices for the difference. -/
theorem cancel_rep (ha : f.grid.Rep |a|) (hb : f.grid.Rep |b|)
    (h₁ : |a + b| ≤ |a|) (h₂ : |a + b| ≤ |b|) : f.grid.Rep |a + b| := by
  obtain ⟨m, e, hm, he, hma⟩ := ha
  obtain ⟨n, t, hn, ht, hnb⟩ := hb
  rcases le_total e t with h | h
  · apply fits hma hnb he le_rfl h
    rw [hma] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (by positivity))
  · apply fits hma hnb ht h le_rfl
    rw [hnb] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by positivity))

/-- All sums in the bottom binade or smaller fit at the least quantum. -/
private theorem bottom_rep (ha : f.grid.Rep |a|) (hb : f.grid.Rep |b|)
    (h : |a + b| ≤ (2 : ℚ) ^ f.prec * 2 ^ f.qmin) : f.grid.Rep |a + b| := by
  obtain ⟨m, e, _, he, hma⟩ := ha
  obtain ⟨n, t, _, ht, hnb⟩ := hb
  exact fits hma hnb (by simp [Grid.Admits, BinFormat.grid])
    (he _ (by simp [BinFormat.grid])) (ht _ (by simp [BinFormat.grid])) h

theorem sum_error (ha : f.grid.Rep |a|) (hb : f.grid.Rep |b|) (hr : Rounded f (a + b) r) :
    |a + b - r| ≤ |a + b| * (2 : ℚ) ^ (-(f.prec : ℤ)) := by
  rcases le_total ((2 : ℚ) ^ f.emin) |a + b| with h | h
  · rw [hr.dist, abs_sub_comm]
    exact Precision.normal_error h hr.mag
  · have hx : f.grid.Rep |a + b| := by
      apply bottom_rep ha hb
      apply h.trans
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by unfold BinFormat.qmin; omega)
    rw [fixed hr hx, sub_self, abs_zero]
    positivity

theorem lower (hr : Rounded f x r) {c : ℚ} (hc : f.grid.Rep c) (h : c ≤ |x|) :
    c ≤ |r| := by
  have hn := Precision.nearest_le hr.mag hc
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn
  linarith [neg_le_abs (|r| - |x|)]

private theorem upper (hr : Rounded f x r) {c : ℚ} (hc : f.grid.Rep c) (h : |x| ≤ c) :
    |r| ≤ c := by
  have hn := Precision.nearest_le hr.mag hc
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
  linarith [le_abs_self (|r| - |x|)]

/-- If neither step from x passes zero, the endpoints have compatible signs. -/
private theorem compatible (hb : |x - b| ≤ |x|) (hr : |x - r| ≤ |x|) :
    |r - b| = abs (|r| - |b|) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le] at hb hr
    rw [abs_of_nonneg (show 0 ≤ r by linarith), abs_of_nonneg (show 0 ≤ b by linarith)]
  · rw [abs_of_nonpos hx, abs_le] at hb hr
    rw [abs_of_nonpos (show r ≤ 0 by linarith), abs_of_nonpos (show b ≤ 0 by linarith)]
    rw [neg_sub_neg, abs_sub_comm]

/-- Rounded Sterbenz. The lower comparison point b/2 may be off the
subnormal lattice. In that case the difference fits at the least quantum. -/
theorem close_sub (hb : f.grid.Rep |b|) (hr : Rounded f x r)
    (hx : |x - b| ≤ |b|) (hy : |x - b| ≤ |x|) :
    f.grid.Rep |r - b| ∧ |r - b| ≤ |b| := by
  have hz := near hr (c := 0) (by simpa using f.grid.rep_zero (K := ℚ))
  rw [sub_zero] at hz
  have hd := compatible hy hz
  have htri := abs_abs_sub_abs_le_abs_sub x b
  rw [abs_le] at htri
  obtain ⟨n, e, hn, he, hbe⟩ := hb
  have hneg : f.grid.Rep |-b| := by rw [abs_neg]; exact ⟨n, e, hn, he, hbe⟩
  have hdouble : f.grid.Rep (2 * |b|) := by
    refine ⟨n, e + 1, hn, he.mono (by omega), ?_⟩
    rw [hbe, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    ring
  have hu := upper hr hdouble (by linarith)
  have hdle : |r - b| ≤ |b| := by
    rw [hd, abs_le]
    constructor <;> linarith [abs_nonneg r]
  refine ⟨?_, hdle⟩
  by_cases h : f.qmin < e
  · have hhalf : f.grid.Rep (|b| / 2) := by
      refine ⟨n, e - 1, hn, ?_, ?_⟩
      · simp only [Grid.Admits, BinFormat.grid, Option.mem_def, Option.some.injEq]
        omega
      · rw [hbe, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
        ring
    have hl := lower hr hhalf (by linarith)
    have hrle : |r - b| ≤ |r| := by
      rw [hd, abs_le]
      constructor <;> linarith [abs_nonneg b]
    rw [sub_eq_add_neg] at hdle hrle ⊢
    exact cancel_rep hr.mag.rep hneg hrle (by simpa using hdle)
  · have heq : e = f.qmin := le_antisymm (le_of_not_gt h) (he _ (by simp [BinFormat.grid]))
    rw [sub_eq_add_neg] at hdle ⊢
    apply bottom_rep hr.mag.rep hneg
    rw [hbe, heq] at hdle
    exact hdle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by positivity))

/-- Recovery of the small addend from a rounded sum and its dominant operand. -/
theorem recover (ha : f.grid.Rep |a|) (hb : f.grid.Rep |b|)
    (hr : Rounded f (a + b) r) (ho : |b| ≤ |a|) :
    f.grid.Rep |r - a| ∧ |r - a| ≤ |a| := by
  by_cases hc : |a + b| ≤ |b|
  · rw [fixed hr (cancel_rep ha hb (hc.trans ho) hc), add_sub_cancel_left]
    exact ⟨hb, ho⟩
  · exact close_sub ha hr (by simpa using ho) (by simpa using le_of_not_ge hc)

/-- When the larger operand comes second, the rounded virtual addend v
is close enough to b for exact subtraction, even if v differs from s-a. -/
theorem virtual_sub {s v : ℚ} (ha : f.grid.Rep |a|) (hb : f.grid.Rep |b|)
    (hs : Rounded f (a + b) s) (hv : Rounded f (s - a) v) (ho : |a| ≤ |b|) :
    f.grid.Rep |b - v| ∧ |b - v| ≤ |b| := by
  have hu : (2 : ℚ) ^ (-(f.prec : ℤ)) ≤ 1 / 4 := calc
    _ ≤ (2 : ℚ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := f.two_le_prec; omega)
    _ = _ := by norm_num
  have he : |s - a - b| ≤ |b| / 2 := by
    rw [sub_sub, abs_sub_comm]
    have h := (sum_error ha hb hs).trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    linarith [abs_add_le a b]
  have ht := abs_abs_sub_abs_le_abs_sub (s - a) b
  rw [abs_le] at ht
  rw [abs_sub_comm b v]
  exact close_sub hb hv (by linarith [abs_nonneg b]) (by linarith)

end Silmaril.Proofs.Numeric.EFT.Add

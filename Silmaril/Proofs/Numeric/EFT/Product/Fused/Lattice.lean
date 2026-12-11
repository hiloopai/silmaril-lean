module

public import Silmaril.Numeric.EFT.Product.Defs
public import Silmaril.Numeric.EFT.Add.Defs
import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

/-! Product residuals on a binary grid. Range is imposed on the rounded
high word only. All exponents refer to the quantum of an integer coefficient. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product.Fused

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.EFT.Add Silmaril.Numeric.EFT.Product

variable {f : BinFormat} {x y q h : ℚ} {e d : ℤ}

private theorem multiple_abs : Multiple e |x| ↔ Multiple e x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨-m, ?_⟩ <;> push_cast <;> linarith

private theorem finer {n : ℕ} (hx : |x| = n * (2 : ℚ) ^ d) (he : e ≤ d) : Multiple e x := by
  apply multiple_abs.mp
  refine ⟨n * 2 ^ (d - e).toNat, ?_⟩
  push_cast
  rw [hx, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 2
  omega

private theorem word_multiple (hx : f.grid.Rep |x|) : Multiple f.qmin x := by
  obtain ⟨_, _, _, hd, hv⟩ := hx
  exact finer hv (hd _ rfl)

theorem sum_multiple (hx : f.grid.Rep |x|) (hy : f.grid.Rep |y|) :
    Multiple f.qmin (x + y) := by
  obtain ⟨m, rfl⟩ := word_multiple hx
  obtain ⟨n, rfl⟩ := word_multiple hy
  exact ⟨m + n, by simp [add_mul]⟩

private theorem fits (hm : Multiple e x) (he : f.grid.Admits e)
    (hb : |x| ≤ (2 : ℚ) ^ f.prec * 2 ^ e) : f.grid.Rep |x| := by
  obtain ⟨k, rfl⟩ := hm
  have hp : 0 < (2 : ℚ) ^ e := by positivity
  have ha : |(k : ℚ)| = k.natAbs := by simp
  rw [abs_mul, abs_of_pos hp, ha] at hb ⊢
  exact f.grid.rep_mul f.one_le_prec (by exact_mod_cast le_of_mul_le_mul_right hb hp) he

/-- Above the endpoint of the p-bit lattice at e, even the lower neighbor
is at least the endpoint, so the rounded word is aligned at e. -/
private theorem rounded_multiple (hr : Rounded f q h) (he : f.grid.Admits e)
    (hl : (2 : ℚ) ^ f.prec * 2 ^ e ≤ |q|) : Multiple e h := by
  have ht : f.grid.Rep ((2 : ℚ) ^ f.prec * 2 ^ e) := by
    simpa [BinFormat.grid] using f.grid.rep_mul (K := ℚ) f.one_le_prec (k := 2 ^ f.prec) le_rfl he
  have hn := Precision.nearest_le hr.mag ht
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hn
  have hh : (2 : ℚ) ^ f.prec * 2 ^ e ≤ |h| := by linarith [neg_le_abs (|h| - |q|)]
  obtain ⟨n, d, hn', _, hv⟩ := hr.mag.rep
  apply finer hv
  by_contra! hd
  have hu : |h| < (2 : ℚ) ^ f.prec * 2 ^ e := calc
    |h| = n * (2 : ℚ) ^ d := hv
    _ < 2 ^ f.prec * (2 : ℚ) ^ d := mul_lt_mul_of_pos_right (by exact_mod_cast hn') (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hd.le) (by positivity)
  exact (not_lt_of_ge hh) hu

/-- A proof grid with enough coefficient bits and a low enough exponent
floor for every product. The computation never widens. -/
private def wide (f : BinFormat) : BinFormat where
  prec := f.prec + f.prec
  emax := f.emax + f.emax
  two_le_prec := by have := f.two_le_prec; omega
  one_le_emax := by have := f.one_le_emax; omega

private theorem residual (hq : (wide f).grid.Rep |q|) (hm : Multiple f.qmin q)
    (hr : Rounded f q h) : f.grid.Rep |q - h| ∧ |q - h| ≤ |h| := by
  obtain ⟨n, d, hn, _, hv⟩ := hq
  let e := max d f.qmin
  have he : f.grid.Admits e := by simp [Grid.Admits, BinFormat.grid, e]
  have mq : Multiple e q := by
    rcases le_total d f.qmin with hl | hl
    · simpa [e, max_eq_right hl] using hm
    · exact finer hv (max_le le_rfl hl)
  by_cases hb : |q| ≤ (2 : ℚ) ^ f.prec * 2 ^ e
  · have hz := Precision.nearest_le hr.mag (fits mq he hb)
    rw [abs_sub_comm |h| |q|, ← hr.dist, sub_self, abs_zero] at hz
    rw [le_antisymm hz (abs_nonneg _)]
    exact ⟨f.grid.rep_zero, abs_nonneg _⟩
  have hl := le_of_not_ge hb
  have normal : (2 : ℚ) ^ f.emin ≤ |q| := by
    apply le_trans _ hl
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    apply zpow_le_zpow_right₀ (by norm_num)
    have := le_max_right d f.qmin
    unfold e BinFormat.qmin at *
    omega
  have err : |q - h| ≤ |q| * (2 : ℚ) ^ (-(f.prec : ℤ)) := by
    rw [hr.dist, abs_sub_comm]
    exact Precision.normal_error normal hr.mag
  constructor
  · obtain ⟨i, hi⟩ := mq
    obtain ⟨j, hj⟩ := rounded_multiple hr he hl
    have md : Multiple e (q - h) := ⟨i - j, by simp [hi, hj, sub_mul]⟩
    apply fits md he
    have hu : |q| ≤ (2 : ℚ) ^ (f.prec + f.prec) * 2 ^ e := by
      rw [hv]
      change n < 2 ^ (f.prec + f.prec) at hn
      exact mul_le_mul (by exact_mod_cast hn.le)
        (zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)) (by positivity) (by positivity)
    refine err.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_)
    rw [pow_add, zpow_neg, zpow_natCast]
    field_simp
  · have hu : (2 : ℚ) ^ (-(f.prec : ℤ)) ≤ 1 / 2 := by
      have hp := f.one_le_prec
      calc
        _ ≤ (2 : ℚ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = _ := by norm_num
    have he' := err.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg q))
    linarith only [he', abs_sub_abs_le_abs_sub q h]

theorem product_residual (hx : f.grid.Rep |x|) (hy : f.grid.Rep |y|)
    (hr : Rounded f (x * y) h) (hm : Multiple f.qmin (x * y)) :
    f.grid.Rep |x * y - h| ∧ |x * y - h| ≤ |h| := by
  apply residual _ hm hr
  rw [abs_mul]
  apply Precision.product_rep (a := f) (b := f) (w := wide f) le_rfl _ hx hy
  simp only [wide, BinFormat.qmin, BinFormat.emin]
  omega

end Silmaril.Proofs.Numeric.EFT.Product.Fused

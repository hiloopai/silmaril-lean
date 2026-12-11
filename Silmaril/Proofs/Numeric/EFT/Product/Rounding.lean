module

public import Silmaril.Numeric.EFT.Product.Defs
public import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

/-! Signed lattice bounds for the individual packed operations. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product

open Silmaril.Numeric.EFT.Product Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Ieee754.Std DoubleDouble

local notation "fmt" => Interchange.binary64.fmt

abbrev Q (e : ℤ) : ℚ := 2 ^ e

theorem Qpos (e : ℤ) : 0 < Q e := by unfold Q; positivity

theorem Qmono {e d : ℤ} (h : e ≤ d) : Q e ≤ Q d :=
  zpow_le_zpow_right₀ (by norm_num) h

theorem Qadd (e d : ℤ) : Q (e + d) = Q e * Q d :=
  zpow_add₀ (by norm_num) _ _

theorem range_of_le {e : ℤ} {x : ℚ} (h : |x| ≤ Q e) (he : e ≤ 1023) :
    |x| ≤ (fmt).maxFinite :=
  (h.trans (Qmono he)).trans (by decide +kernel)

variable {e d : ℤ} {x y : ℚ}

theorem finer (h : Multiple d x) (he : e ≤ d) : Multiple e x := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * 2 ^ (d - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 2
  omega

theorem multiple_abs : Multiple e |x| ↔ Multiple e x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨-m, ?_⟩ <;> push_cast <;> linarith

theorem multiple_sub (hx : Multiple e x) (hy : Multiple e y) : Multiple e (x - y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m - n, by simp [sub_mul]⟩

theorem multiple_mul (hx : Multiple e x) (hy : Multiple d y) : Multiple (e + d) (x * y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m * n, by rw [Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring⟩

theorem rep (h : Multiple e x) (he : -1074 ≤ e) (hb : |x| ≤ Q (e + 53)) :
    (fmt).grid.Rep |x| := by
  obtain ⟨k, rfl⟩ := h
  have ha : |(k : ℚ)| = k.natAbs := by simp
  rw [abs_mul, abs_of_pos (Qpos e), ha] at hb ⊢
  rw [Qadd, mul_comm (Q e)] at hb
  have h' : (k.natAbs : ℚ) ≤ 2 ^ (53 : ℕ) := le_of_mul_le_mul_right hb (Qpos e)
  apply Grid.rep_mul (fmt).grid (fmt).one_le_prec (show k.natAbs ≤ 2 ^ 53 by exact_mod_cast h')
  simpa [Grid.Admits, BinFormat.grid] using (show (fmt).qmin ≤ e from he)

/-- At or above the start of a binade, all grid points are on its lattice. -/
theorem coarse (hx : (fmt).grid.Rep |x|) (hb : Q (e + 52) ≤ |x|) : Multiple e x := by
  obtain ⟨m, d, hm, _, hv⟩ := hx
  have hm' : (m : ℚ) < Q 53 := by
    change m < 2 ^ 53 at hm
    change (m : ℚ) < 2 ^ (53 : ℕ)
    exact_mod_cast hm
  have hu : |x| < Q (d + 53) := by
    rw [hv, Qadd, mul_comm (Q d)]
    exact mul_lt_mul_of_pos_right hm' (Qpos d)
  have he : e ≤ d := by
    by_contra! h
    exact (not_lt_of_ge (Qmono (by omega : d + 53 ≤ e + 52))) (hb.trans_lt hu)
  exact multiple_abs.mp (finer ⟨m, hv⟩ he)

/-- Numeric observation of a nearest-even operation, independent of zero sign. -/
structure Rounded (q r : ℚ) : Prop where
  mag : ∃ s, (fmt).grid.RoundMag .nearestTiesToEven s |q| |r|
  dist : |r - q| = abs (|r| - |q|)

theorem Rounded.exact {q r : ℚ} (h : Rounded q r) (hq : (fmt).grid.Rep |q|) : r = q := by
  obtain ⟨_, hr⟩ := h.mag
  have hz := Precision.nearest_le hr hq
  rw [← h.dist, sub_self, abs_zero] at hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

theorem Rounded.align {q r : ℚ} (h : Rounded q r) (he : -1074 ≤ e)
    (hl : Q (e + 52) ≤ |q|) : Multiple e r := by
  obtain ⟨_, hr⟩ := h.mag
  apply coarse hr.rep
  have hc : (fmt).grid.Rep (Q (e + 52)) := by
    rw [← abs_of_pos (Qpos _)]
    apply rep (e := e + 52) ⟨1, by simp [Q]⟩ (by omega)
    rw [abs_of_pos (Qpos _)]
    exact Qmono (by omega)
  have hn := Precision.nearest_le hr hc
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hn
  linarith [neg_le_abs (|r| - |q|)]

/-- A uniform half-quantum bound up to and including the next power of two. -/
theorem Rounded.bound {q r : ℚ} (h : Rounded q r) (he : -1074 ≤ e)
    (hu : |q| ≤ Q (e + 53)) : |r - q| ≤ Q (e - 1) := by
  obtain ⟨_, hr⟩ := h.mag
  by_cases hz : q = 0
  · subst q
    rw [h.exact (by simpa using (fmt).grid.rep_zero (K := ℚ)), sub_self, abs_zero]
    exact (Qpos _).le
  rcases hu.lt_or_eq with ht | ht
  · have hp := abs_pos.mpr hz
    have hl : Int.log 2 |q| < e + 53 :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hp).mp (by simpa [Q] using ht)
    have hq : (fmt).grid.qexp |q| ≤ e := by
      change max (Int.log 2 |q| - 52) (-1074) ≤ e
      omega
    rw [h.dist]
    exact (Precision.half_quantum hp hr).trans (Qmono (by omega))
  · have hm : Multiple (e + 53) |q| := ⟨1, by simpa [Q] using ht⟩
    rw [h.exact (rep (finer (multiple_abs.mp hm) (by omega)) he ht.le), sub_self, abs_zero]
    exact (Qpos _).le

end Silmaril.Proofs.Numeric.EFT.Product

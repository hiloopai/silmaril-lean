module

public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Numeric.Ieee754.Std.EncodingCorrect
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std Silmaril.Numeric.Ieee754.Precision

variable {f : BinFormat} {neg : Bool} {x r c : ℚ}

theorem nearest_le {g : Grid} (hr : g.RoundMag .nearestTiesToEven neg x r) (hc : g.Rep c) :
    |r - x| ≤ |c - x| := by
  obtain ⟨d, u, hd, hu, rfl⟩ := hr
  have hd' := hd.2.1
  have hu' := hu.2.1
  have h : min (x - d) (u - x) ≤ |c - x| := by
    rcases le_total c x with hcx | hxc
    · rw [abs_of_nonpos (sub_nonpos.mpr hcx)]
      exact (min_le_left _ _).trans (by linarith [hd.2.2 c hc hcx])
    · rw [abs_of_nonneg (sub_nonneg.mpr hxc)]
      exact (min_le_right _ _).trans (sub_le_sub_right (hu.2.2 c hc hxc) x)
  apply le_trans _ h
  simp only [pick, pickBy]
  split_ifs <;> rw [le_min_iff, abs_le, abs_le] <;> constructor <;> constructor <;> linarith

theorem half_quantum (hx : 0 < x) (hr : f.grid.RoundMag .nearestTiesToEven neg x r) :
    |r - x| ≤ (2 : ℚ) ^ (f.grid.qexp x - 1) := by
  have hd := f.grid.isDown_floor f.one_le_prec hx
  have hu := f.grid.isUp_ceil f.one_le_prec hx
  have hl := nearest_le hr hd.1
  have hh := nearest_le hr hu.1
  rw [abs_of_nonpos (sub_nonpos.mpr hd.2.1)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2.1)] at hh
  let q := (2 : ℚ) ^ f.grid.qexp x
  have hgap : (⌈x / q⌉₊ : ℚ) ≤ (⌊x / q⌋₊ : ℚ) + 1 := by
    exact_mod_cast Nat.ceil_le_floor_add_one (x / q)
  have h := mul_le_mul_of_nonneg_right hgap (show 0 ≤ q by unfold q; positivity)
  rw [add_mul, one_mul] at h
  unfold q at h
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
  linarith only [hl, hh, h]

theorem normal_error (hx : (2 : ℚ) ^ f.emin ≤ x)
    (hr : f.grid.RoundMag .nearestTiesToEven neg x r) :
    |r - x| ≤ x * (2 : ℚ) ^ (-(f.prec : ℤ)) := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have he : f.emin ≤ Int.log 2 x :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hp).mp (by simpa using hx)
  have hq : f.grid.qexp x - 1 = Int.log 2 x + (-(f.prec : ℤ)) := by
    simp only [Grid.qexp, Grid.clamp, BinFormat.grid, BinFormat.qmin]
    omega
  refine (half_quantum hp hr).trans ?_
  rw [hq, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (Grid.two_zpow_log_le hp) (by positivity)

theorem subnormal_error (hx : 0 ≤ x) (ht : x < (2 : ℚ) ^ f.emin)
    (hr : f.grid.RoundMag .nearestTiesToEven neg x r) :
    |r - x| ≤ (2 : ℚ) ^ (f.emin - (f.prec : ℤ)) := by
  rcases hx.lt_or_eq with hp | rfl
  · have he : Int.log 2 x < f.emin :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hp).mp (by simpa using ht)
    have hq : f.grid.qexp x - 1 = f.emin - (f.prec : ℤ) := by
      simp only [Grid.qexp, Grid.clamp, BinFormat.grid, BinFormat.qmin]
      omega
    rw [← hq]
    exact half_quantum hp hr
  · exact (nearest_le hr f.grid.rep_zero).trans (by simp; positivity)

theorem finite_error {tin : TininessDetection} {res : Datum} {fl : Flags}
    (hx : 0 ≤ x) (hm : x ≤ f.maxFinite)
    (hs : RoundSpec f tin .nearestTiesToEven neg x res fl) :
    res = .fin neg (nearest f neg x) ∧ |nearest f neg x - x| ≤ errorBound f x := by
  have hr := f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven neg hx
  have hmax : nearest f neg x ≤ f.maxFinite := by
    obtain ⟨d, u, hd, hu, h | h⟩ := hr.bounds
    · exact h.le.trans (hd.2.1.trans hm)
    · exact h.le.trans (hu.2.2 _ f.rep_maxFinite hm)
  constructor
  · rw [(hs.unique (roundQ_spec f tin .nearestTiesToEven neg hx)).1]
    exact ite_eq_right (not_lt.mpr hmax)
  · unfold errorBound
    split_ifs with ht
    · exact subnormal_error hx ht hr
    · exact normal_error (le_of_not_gt ht) hr

theorem wider_le {w : BinFormat} (hp : f.prec ≤ w.prec) (hq : w.qmin ≤ f.qmin)
    (hx : 0 ≤ x) : |nearest w neg x - x| ≤ |nearest f neg x - x| := by
  apply nearest_le (w.grid.roundMagQ_spec w.one_le_prec .nearestTiesToEven neg hx)
  obtain ⟨n, e, hn, he, hr⟩ := (f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven neg hx).rep
  refine ⟨n, e, hn.trans_le (Nat.pow_le_pow_right (by decide) hp), ?_, hr⟩
  simpa [Grid.Admits, BinFormat.grid] using hq.trans (he f.qmin (by simp [BinFormat.grid]))

end Silmaril.Proofs.Numeric.Ieee754.Precision

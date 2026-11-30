module

public import Silmaril.Science.Geodesy.S2.Defs
import Mathlib.Tactic.Linarith

/-! Algebra of the exact quadratic projection. -/

public section

namespace Silmaril.Proofs.Science.Geodesy.S2

open Silmaril.Science.Geodesy.S2

theorem stToUV_zero : stToUV 0 = -1 := by norm_num [stToUV]
theorem stToUV_half : stToUV (1 / 2) = 0 := by norm_num [stToUV]
theorem stToUV_one : stToUV 1 = 1 := by norm_num [stToUV]

private theorem stToUV_low {s : ℝ} (hs : s ≤ 1 / 2) :
    stToUV s = (1 - 4 * (1 - s) ^ 2) / 3 := by
  rcases hs.lt_or_eq with hs | rfl
  · exact ite_eq_right (not_le.mpr hs)
  · rw [stToUV_half]
    norm_num

theorem stToUV_reflect (s : ℝ) : stToUV (1 - s) = -stToUV s := by
  by_cases h : 1 / 2 ≤ s
  · rw [stToUV_low (by linarith), stToUV, ite_eq_left h]
    ring
  · rw [stToUV_low (le_of_not_ge h), stToUV, ite_eq_left (by linarith)]
    ring

private theorem slope_bounds {d k : ℝ} (hd : 0 ≤ d) (hk₀ : 1 ≤ k) (hk₁ : k ≤ 2) :
    4 / 3 * d ≤ 4 / 3 * (d * k) ∧ 4 / 3 * (d * k) ≤ 8 / 3 * d := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hk₀ hd]
  · nlinarith only [mul_le_mul_of_nonneg_left hk₁ hd]

theorem stToUV_slope_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    4 / 3 * (b - a) ≤ stToUV b - stToUV a ∧
      stToUV b - stToUV a ≤ 8 / 3 * (b - a) := by
  have low {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
      4 / 3 * (y - x) ≤ stToUV y - stToUV x ∧
        stToUV y - stToUV x ≤ 8 / 3 * (y - x) := by
    rw [stToUV_low hy, stToUV_low (hxy.trans hy)]
    have he : (1 - 4 * (1 - y) ^ 2) / 3 - (1 - 4 * (1 - x) ^ 2) / 3 =
        4 / 3 * ((y - x) * (2 - x - y)) := by ring
    rw [he]
    exact slope_bounds (sub_nonneg.mpr hxy) (by linarith) (by linarith)
  have high {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      4 / 3 * (y - x) ≤ stToUV y - stToUV x ∧
        stToUV y - stToUV x ≤ 8 / 3 * (y - x) := by
    rw [stToUV, ite_eq_left (hx.trans hxy), stToUV, ite_eq_left hx]
    have he : (4 * y ^ 2 - 1) / 3 - (4 * x ^ 2 - 1) / 3 =
        4 / 3 * ((y - x) * (x + y)) := by ring
    rw [he]
    exact slope_bounds (sub_nonneg.mpr hxy) (by linarith) (by linarith)
  by_cases hb' : b ≤ 1 / 2
  · exact low ha hab hb'
  by_cases ha' : 1 / 2 ≤ a
  · exact high ha' hab hb
  obtain ⟨hl₀, hl₁⟩ := low ha (le_of_not_ge ha') le_rfl
  obtain ⟨hh₀, hh₁⟩ := high le_rfl (le_of_not_ge hb') hb
  exact ⟨by linarith only [hl₀, hh₀], by linarith only [hl₁, hh₁]⟩

theorem stToUV_strictMonoOn : StrictMonoOn stToUV stInterval := by
  intro a ha b hb hab
  have h := (stToUV_slope_bounds ha.1 hab.le hb.2).1
  linarith only [hab, h]

theorem stToUV_mem {s : ℝ} (hs : s ∈ stInterval) : stToUV s ∈ uvInterval := by
  have h₀ := (stToUV_slope_bounds le_rfl hs.1 hs.2).1
  have h₁ := (stToUV_slope_bounds hs.1 hs.2 le_rfl).1
  rw [stToUV_zero] at h₀
  rw [stToUV_one] at h₁
  exact ⟨by linarith only [hs.1, h₀], by linarith only [hs.2, h₁]⟩

theorem stToUV_abs_sub_le {a b : ℝ} (ha : a ∈ stInterval) (hb : b ∈ stInterval) :
    |stToUV a - stToUV b| ≤ 8 / 3 * |a - b| := by
  have ordered {x y : ℝ} (hx : x ∈ stInterval) (hy : y ∈ stInterval) (h : x ≤ y) :
      |stToUV y - stToUV x| ≤ 8 / 3 * |y - x| := by
    obtain ⟨hl, hu⟩ := stToUV_slope_bounds hx.1 h hy.2
    rw [abs_of_nonneg (by linarith only [hl, h]), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hu
  rcases le_total b a with h | h
  · exact ordered hb ha h
  · rw [abs_sub_comm (stToUV a), abs_sub_comm a]
    exact ordered ha hb h

theorem uvToST_stToUV {s : ℝ} (hs : s ∈ stInterval) : uvToST (stToUV s) = s := by
  have hmid : (1 / 2 : ℝ) ∈ stInterval := by norm_num [stInterval]
  by_cases h : 1 / 2 ≤ s
  · have sign := stToUV_strictMonoOn.monotoneOn hmid hs h
    rw [stToUV_half] at sign
    have he : 1 + 3 * stToUV s = (2 * s) ^ 2 := by rw [stToUV, ite_eq_left h]; ring
    rw [uvToST, ite_eq_left sign, he, Real.sqrt_sq (by linarith)]
    ring
  · have sign := stToUV_strictMonoOn hs hmid (lt_of_not_ge h)
    rw [stToUV_half] at sign
    have he : 1 - 3 * stToUV s = (2 * (1 - s)) ^ 2 := by rw [stToUV, ite_eq_right h]; ring
    rw [uvToST, ite_eq_right (not_le.mpr sign), he, Real.sqrt_sq (by linarith)]
    ring

private theorem sqrt_mem {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 4) :
    1 ≤ Real.sqrt x ∧ Real.sqrt x ≤ 2 := by
  have hl := Real.sqrt_le_sqrt h₁
  have hu := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_one] at hl
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hfour] at hu
  exact ⟨hl, hu⟩

theorem uvToST_mem {u : ℝ} (hu : u ∈ uvInterval) : uvToST u ∈ stInterval := by
  rw [uvToST]
  rcases le_or_gt 0 u with h | h
  · rw [ite_eq_left h]
    obtain ⟨hl, hh⟩ := sqrt_mem (x := 1 + 3 * u) (by linarith) (by linarith only [hu.2])
    exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right (not_le.mpr h)]
    obtain ⟨hl, hh⟩ := sqrt_mem (x := 1 - 3 * u) (by linarith) (by linarith only [hu.1])
    exact ⟨by linarith, by linarith⟩

theorem stToUV_uvToST {u : ℝ} (_hu : u ∈ uvInterval) : stToUV (uvToST u) = u := by
  rw [uvToST]
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [ite_eq_right (not_le.mpr h)]
    have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 < 1 - 3 * u)
    rw [Real.sqrt_one] at hs
    rw [stToUV, ite_eq_right (by linarith)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 - 3 * u by linarith)]
  · rw [ite_eq_left (le_refl (0 : ℝ)), mul_zero, add_zero, Real.sqrt_one, stToUV_half]
  · rw [ite_eq_left h.le]
    have hs := Real.sqrt_le_sqrt (show 1 ≤ 1 + 3 * u by linarith)
    rw [Real.sqrt_one] at hs
    rw [stToUV, ite_eq_left (by linarith)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 3 * u by linarith)]

theorem uvToST_strictMonoOn : StrictMonoOn uvToST uvInterval := by
  intro a ha b hb hab
  by_contra! h
  have hm := stToUV_strictMonoOn.monotoneOn (uvToST_mem hb) (uvToST_mem ha) h
  rw [stToUV_uvToST hb, stToUV_uvToST ha] at hm
  exact hab.not_ge hm

end Silmaril.Proofs.Science.Geodesy.S2

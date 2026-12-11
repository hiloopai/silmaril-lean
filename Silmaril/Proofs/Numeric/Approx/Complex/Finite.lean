module

public import Silmaril.Numeric.Approx.Complex.Defs
import Silmaril.Numeric.Approx.Core.Thms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.Approx.Complex

open Silmaril.Numeric.Approx

variable {α κ : Type*}

theorem exact?_coherent [GeneralView α] [RealView κ] [GeneralExactView α κ] (z : Rect α) :
    (z.exact? (κ := κ)).map Rect.toComplex = z.toComplex? := by
  unfold Rect.exact? Rect.toComplex? Rect.components Rect.map
  rw [← GeneralExactView.coherent (κ := κ) z.re, ← GeneralExactView.coherent (κ := κ) z.im]
  generalize toGeneralExact (κ := κ) z.re = a
  generalize toGeneralExact (κ := κ) z.im = b
  rcases a with (_ | (_ | a)) | _ <;> rcases b with (_ | (_ | b)) | _ <;> rfl

theorem toComplex?_eq_some [GeneralView α] (z : Rect α) (w : ℂ) :
    z.toComplex? = some w ↔
      toValue z.re = Value.finite w.re ∧ toValue z.im = Value.finite w.im := by
  unfold Rect.toComplex? Rect.components Rect.map
  constructor
  · generalize toValue z.re = a
    generalize toValue z.im = b
    rcases a with (_ | (_ | a)) | _ <;> rcases b with (_ | (_ | b)) | _ <;>
      simp only [Rect.finitePair?, Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq, false_implies]
    rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    rfl

variable (z w : Rect ℚ)

theorem factor_pos : 0 < z.factor := by
  unfold Rect.factor
  split
  · exact zero_lt_one
  · rename_i h
    by_cases hr : z.re = 0
    · have hi : z.im ≠ 0 := by
        intro hi
        apply h
        exact congrArg₂ Rect.mk hr hi
      exact lt_of_lt_of_le (abs_pos.mpr hi) (le_max_right _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr hr) (le_max_left _ _)

private theorem abs_normalized (x k : ℚ) (h : 0 < k) : |k⁻¹ * x| = |x| / k := by
  rw [abs_mul, abs_inv, abs_of_pos h, div_eq_inv_mul]

theorem normalized_max (h : z ≠ 0) : max |z.normalized.re| |z.normalized.im| = 1 := by
  have hp := factor_pos z
  change max |z.factor⁻¹ * z.re| |z.factor⁻¹ * z.im| = 1
  rw [abs_normalized _ _ hp, abs_normalized _ _ hp]
  have hf : max |z.re| |z.im| = z.factor := by simp [Rect.factor, h]
  rcases le_total |z.re| |z.im| with ha | ha
  · rw [max_eq_right (div_le_div_of_nonneg_right ha hp.le), ← max_eq_right ha, hf,
      div_self hp.ne']
  · rw [max_eq_left (div_le_div_of_nonneg_right ha hp.le), ← max_eq_left ha, hf,
      div_self hp.ne']

theorem normalized_normSq (h : z ≠ 0) :
    1 ≤ z.normalized.normSq ∧ z.normalized.normSq ≤ 2 := by
  have hm := normalized_max z h
  generalize z.normalized = v at *
  have hr := le_max_left |v.re| |v.im|
  have hi := le_max_right |v.re| |v.im|
  rw [hm] at hr hi
  unfold Rect.normSq
  rcases max_choice |v.re| |v.im| with ha | ha <;> rw [ha] at hm <;>
    constructor <;> nlinarith [sq_abs v.re, sq_abs v.im, abs_nonneg v.re, abs_nonneg v.im]

private theorem scale_scale (a b : ℚ) :
    Rect.scale a (Rect.scale b z) = Rect.scale (a * b) z := by
  simp [Rect.scale, mul_assoc]

private theorem mul_scale (a b : ℚ) :
    (Rect.scale a z).mul (Rect.scale b w) = Rect.scale (a * b) (z.mul w) := by
  unfold Rect.mul Rect.scale
  congr 1 <;> ring

theorem scaledMul_eq : z.scaledMul w = z.mul w := by
  unfold Rect.scaledMul Rect.normalized
  rw [mul_scale, scale_scale]
  have hz := (factor_pos z).ne'
  have hw := (factor_pos w).ne'
  have h : z.factor * w.factor * (z.factor⁻¹ * w.factor⁻¹) = 1 := by field_simp
  simp [h, Rect.scale]

theorem scaledDiv?_eq (h : w ≠ 0) :
    z.scaledDiv? w = some (Rect.scale w.normSq⁻¹ (z.mul w.conj)) := by
  have hz := (factor_pos z).ne'
  have hw := (factor_pos w).ne'
  have hc : w.normalized.conj = Rect.scale w.factor⁻¹ w.conj := by
    simp [Rect.conj, Rect.normalized, Rect.scale]
  have hn : w.normalized.normSq = w.factor⁻¹ ^ 2 * w.normSq := by
    simp only [Rect.normSq, Rect.normalized, Rect.scale]
    ring
  have hp : w.normSq ≠ 0 := by
    intro he
    have H := (normalized_normSq w h).1
    rw [hn, he, mul_zero] at H
    exact not_le_of_gt zero_lt_one H
  simp only [Rect.scaledDiv?, ite_eq_right h, hc, hn]
  rw [Rect.normalized, mul_scale, scale_scale]
  congr 2
  field_simp

theorem scaledDiv?_correct (h : w ≠ 0) :
    (z.scaledDiv? w).map Rect.toComplex = some (z.toComplex / w.toComplex) := by
  rw [scaledDiv?_eq z w h, Option.map_some]
  congr 1
  apply Complex.ext <;>
    simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, Rect.toComplex,
      Rect.scale, Rect.normSq, Rect.mul, Rect.conj] <;> ring

end Silmaril.Proofs.Numeric.Approx.Complex

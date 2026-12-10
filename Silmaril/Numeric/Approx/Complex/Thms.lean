module

public import Silmaril.Numeric.Approx.Complex.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Approx.Complex.Finite

/-! Finite complex interpretation and exact arithmetic laws. -/

public section

namespace Silmaril.Numeric.Approx.Rect

variable {α κ : Type*}

theorem scientific [OfNat α 0] [OfScientific α] (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Rect α) = ⟨OfScientific.ofScientific m s e, 0⟩ := rfl

@[simp] theorem toComplex_re [RealView α] (z : Rect α) : z.toComplex.re = toReal z.re := rfl
@[simp] theorem toComplex_im [RealView α] (z : Rect α) : z.toComplex.im = toReal z.im := rfl

@[simp] theorem exact_coherent [RealView α] [RealView κ] [ExactView α κ] (z : Rect α) :
    (z.exact (κ := κ)).toComplex = z.toComplex :=
  congrArg₂ Complex.mk (ExactView.coherent (κ := κ) z.re) (ExactView.coherent (κ := κ) z.im)

@[simp] theorem toComplex?_real [RealView α] (z : Rect α) :
    z.toComplex? = some z.toComplex := rfl

@[simp] theorem exact?_real [RealView α] [RealView κ] [ExactView α κ] (z : Rect α) :
    z.exact? (κ := κ) = some z.exact := rfl

theorem exact?_coherent [GeneralView α] [RealView κ] [GeneralExactView α κ] (z : Rect α) :
    (z.exact? (κ := κ)).map Rect.toComplex = z.toComplex? :=
  Proofs.Numeric.Approx.Complex.exact?_coherent z

theorem toComplex?_eq_some [GeneralView α] (z : Rect α) (w : ℂ) :
    z.toComplex? = some w ↔
      toValue z.re = Value.finite w.re ∧ toValue z.im = Value.finite w.im :=
  Proofs.Numeric.Approx.Complex.toComplex?_eq_some z w

theorem finite_iff [GeneralView α] (z : Rect α) :
    (∃ w, z.toComplex? = some w) ↔ IsFinite z.re ∧ IsFinite z.im := by
  simp only [toComplex?_eq_some, IsFinite]
  exact ⟨fun ⟨w, a, b⟩ => ⟨⟨w.re, a⟩, w.im, b⟩,
    fun ⟨⟨x, a⟩, y, b⟩ => ⟨⟨x, y⟩, a, b⟩⟩

variable (z w : Rect ℚ)

@[simp] theorem toComplex_add : (z.add w).toComplex = z.toComplex + w.toComplex := by
  apply Complex.ext <;> simp [add]

@[simp] theorem toComplex_sub : (z.sub w).toComplex = z.toComplex - w.toComplex := by
  apply Complex.ext <;> simp [sub]

@[simp] theorem toComplex_mul : (z.mul w).toComplex = z.toComplex * w.toComplex := by
  apply Complex.ext <;> simp [mul, Complex.mul_re, Complex.mul_im]

@[simp] theorem toComplex_conj : z.conj.toComplex = star z.toComplex := by
  apply Complex.ext <;> simp [conj]

theorem factor_pos : 0 < z.factor := Proofs.Numeric.Approx.Complex.factor_pos z

theorem normalized_max (h : z ≠ 0) : max |z.normalized.re| |z.normalized.im| = 1 :=
  Proofs.Numeric.Approx.Complex.normalized_max z h

theorem normalized_normSq (h : z ≠ 0) :
    1 ≤ z.normalized.normSq ∧ z.normalized.normSq ≤ 2 :=
  Proofs.Numeric.Approx.Complex.normalized_normSq z h

theorem scaledMul_eq : z.scaledMul w = z.mul w :=
  Proofs.Numeric.Approx.Complex.scaledMul_eq z w

@[simp] theorem scaledMul_correct : (z.scaledMul w).toComplex = z.toComplex * w.toComplex := by
  rw [scaledMul_eq, toComplex_mul]

@[simp] theorem scaledDiv?_zero : z.scaledDiv? 0 = none := by simp [scaledDiv?]

theorem scaledDiv?_eq (h : w ≠ 0) :
    z.scaledDiv? w = some (scale w.normSq⁻¹ (z.mul w.conj)) :=
  Proofs.Numeric.Approx.Complex.scaledDiv?_eq z w h

theorem scaledDiv?_correct (h : w ≠ 0) :
    (z.scaledDiv? w).map toComplex = some (z.toComplex / w.toComplex) :=
  Proofs.Numeric.Approx.Complex.scaledDiv?_correct z w h

end Silmaril.Numeric.Approx.Rect

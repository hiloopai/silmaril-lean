module

public import Silmaril.Numeric.Approx.Complex.Profiles.Defs
public import Silmaril.Numeric.Approx.Complex.Bounds.Thms
import Silmaril.Proofs.Numeric.Approx.Complex.Profiles.Values
import Silmaril.Proofs.Numeric.Approx.Complex.Profiles.Agreement

/-! Complex infinity, C projection, signed branch cuts and finite agreement. -/

public section

namespace Silmaril.Numeric.Approx.Rect

open Ieee754

variable {α κ : Type*} {F : Std.Interchange}

theorem classify_infinity (z : Rect (General κ)) :
    z.classify = .infinity ↔ infiniteAxis z.re = true ∨ infiniteAxis z.im = true :=
  Proofs.Numeric.Approx.Complex.Profiles.classify_infinity z

theorem sphere_finite [GeneralView α] [GeneralExactView α ℚ] (z : Rect α) (q : Rect ℚ) :
    z.sphere = .finite q ↔ z.exact? = some q :=
  Proofs.Numeric.Approx.Complex.Profiles.classify_finite _ q

theorem sphere_coherent [GeneralView α] [GeneralExactView α ℚ] {z : Rect α} {q : Rect ℚ}
    (h : z.sphere = .finite q) : z.toComplex? = some q.toComplex := by
  rw [← exact?_coherent (κ := ℚ), (sphere_finite z q).mp h]
  rfl

theorem finite_mul (a b : Rect ℚ) :
    (Sphere.finite a).mul (.finite b) = .finite (a.scaledMul b) := by rw [scaledMul_eq]; rfl

theorem finite_div (a b : Rect ℚ) (h : b ≠ 0) :
    (a.scaledDiv? b).map Sphere.finite = some ((Sphere.finite a).div (.finite b)) :=
  Proofs.Numeric.Approx.Complex.Profiles.finite_div a b h

theorem infinity_mul (a : Rect ℚ) (h : a ≠ 0) :
    Sphere.mul .infinity (.finite a) = .infinity ∧
      Sphere.mul (.finite a) .infinity = .infinity := by simp [Sphere.mul, h]

theorem infinity_mul_infinity : Sphere.mul .infinity .infinity = .infinity := rfl

theorem infinity_div (a : Rect ℚ) :
    Sphere.div .infinity (.finite a) = .infinity ∧
      Sphere.div (.finite a) .infinity = .finite 0 := ⟨rfl, rfl⟩

theorem div_zero (a : Rect ℚ) (h : a ≠ 0) :
    Sphere.div (.finite a) (.finite 0) = .infinity := by simp [Sphere.div, h]

@[simp] theorem signedZero_datum (s : Bool) : (signedZero F s).datum = .fin s 0 :=
  Proofs.Numeric.Approx.Complex.Profiles.signedZero_datum s

@[simp] theorem positiveInf_datum : (positiveInf F).datum = .inf false :=
  Proofs.Numeric.Approx.Complex.Profiles.positiveInf_datum

theorem cproj_infinity (z : Rect (Binary F)) (h : z.sphere = .infinity) :
    z.cproj.re.datum = .inf false ∧ z.cproj.im.datum = .fin z.im.fields.sign 0 := by
  simp [cproj, h]

theorem cproj_other (z : Rect (Binary F)) (h : z.sphere ≠ .infinity) :
    z.cproj = z := by simp [cproj, h]

@[simp] theorem sphere_cproj (z : Rect (Binary F)) : z.cproj.sphere = z.sphere := by
  by_cases h : z.sphere = .infinity <;>
    simp [cproj, h, Proofs.Numeric.Approx.Complex.Profiles.sphere_projected]

@[simp] theorem cproj_idempotent (z : Rect (Binary F)) : z.cproj.cproj = z.cproj :=
  Proofs.Numeric.Approx.Complex.Profiles.cproj_idempotent z

theorem cutRoot_sq {a : ℝ} (h : 0 ≤ a) (s : Bool) :
    cutRoot a s ^ 2 = (-a : ℝ) :=
  Proofs.Numeric.Approx.Complex.Profiles.cutRoot_sq h s

theorem cutRoot_ne {a : ℝ} (h : 0 < a) : cutRoot a true ≠ cutRoot a false :=
  Proofs.Numeric.Approx.Complex.Profiles.cutRoot_ne h

theorem cut_delivery {z : Rect (Binary F)} {a : ℚ} {lower : Bool}
    (hr : z.re.datum = .fin true a) (ha : 0 < a) (hi : z.im.datum = .fin lower 0) :
    ∃ w, z.axisSqrt? = some w ∧ w.re.datum = .fin false 0 ∧
      Std.RoundSpec F.fmt .afterRounding .nearestTiesToEven false (Real.sqrt (a : ℝ))
        (if lower then w.im.datum.neg else w.im.datum)
        (Binary.sqrtWith .nearestTiesToEven (-z.re)).flags :=
  Proofs.Numeric.Approx.Complex.Profiles.cut_delivery hr ha hi

variable {z w : Rect (Binary F)} {u v : Rect ℚ}

/-- Component observations agree, even if final delivery overflows.
Zero signs and flags are outside the comparison. -/
theorem scalarMul_agrees (hz : z.exact? = some u) (hw : w.exact? = some v)
    (hf : MulFits F u v) :
    (z.scalarMul w).map (toGeneralExact (κ := ℚ)) =
      (((u.scaledMul v).roundWith F .nearestTiesToEven).map Result.value).map toGeneralExact :=
  Proofs.Numeric.Approx.Complex.Profiles.scalarMul_agrees hz hw hf

theorem scalarDiv_agrees (hz : z.exact? = some u) (hw : w.exact? = some v)
    (hf : DivFits F u v) (hv : v ≠ 0) :
    (u.scaledDiv? v).map (fun q =>
      ((q.roundWith F .nearestTiesToEven).map Result.value).map (toGeneralExact (κ := ℚ))) =
        some ((z.scalarDiv w).map toGeneralExact) :=
  Proofs.Numeric.Approx.Complex.Profiles.scalarDiv_agrees hz hw hf hv

end Silmaril.Numeric.Approx.Rect

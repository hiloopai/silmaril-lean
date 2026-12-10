module

public import Silmaril.Numeric.Approx.Literal.Ball.Defs
import Silmaril.Numeric.Approx.Ball.Thms

/-! # The displacement is the least adequate radius at a fixed center -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Literal.Ball

open Silmaril.Numeric.Approx

variable {C R : Type*} [GeneralView C] [GeneralView R]

theorem contains_ball_iff (l : Literal) {c : C} {r : R} {q t : ℚ}
    (hc : toValue c = Value.finite q) (hr : toValue r = Value.finite t) :
    l.Contains (Ball.mk c r) ↔ |q - l.value| ≤ t := by
  rw [Literal.Contains, Ball.enclose_finite _ hc hr]
  simp only [Set.mem_image, Ball.mem_points, Real.dist_eq, Value.finite_inj,
    exists_eq_right, abs_sub_comm (l.value : ℝ)]
  exact_mod_cast Iff.rfl

variable [GeneralExactView C ℚ]
private theorem negInf_ne (x : ℝ) : Value.negInf ≠ Value.finite x :=
  ((isFinite_iff x).mp (isFinite x)).2.1.symm

private theorem posInf_ne (x : ℝ) : Value.posInf ≠ Value.finite x :=
  ((isFinite_iff x).mp (isFinite x)).2.2.symm

theorem ball?_eq_some_iff (l : Literal) (c : C) (b : Ball C ℚ) :
    l.ball? c = some b ↔ ∃ q : ℚ, toValue c = Value.finite q ∧ b = ⟨c, |q - l.value|⟩ := by
  rw [← GeneralExactView.coherent (κ := ℚ) c]
  unfold Literal.ball?
  generalize toGeneralExact (κ := ℚ) c = v
  rcases v with (_ | (_ | q)) | _
  · change none = some b ↔ ∃ q : ℚ, Value.negInf = Value.finite q ∧ _
    simp [negInf_ne]
  · change none = some b ↔ ∃ q : ℚ, Value.posInf = Value.finite q ∧ _
    simp [posInf_ne]
  · change some _ = some b ↔ ∃ p : ℚ, Value.finite q = Value.finite p ∧ _
    simp [eq_comm]
  · simp [Value.finite]

theorem ball?_eq_none_iff (l : Literal) (c : C) : l.ball? c = none ↔ ¬ IsFinite c := by
  rw [IsFinite, ← GeneralExactView.coherent (κ := ℚ) c]
  unfold Literal.ball?
  generalize toGeneralExact (κ := ℚ) c = v
  rcases v with (_ | (_ | q)) | _
  · change none = none ↔ ¬ ∃ r, Value.negInf = Value.finite r
    simp [negInf_ne]
  · change none = none ↔ ¬ ∃ r, Value.posInf = Value.finite r
    simp [posInf_ne]
  · change some _ = none ↔ ¬ ∃ r, Value.finite q = Value.finite r
    simp
  · simp [Value.finite]

end Silmaril.Proofs.Numeric.Approx.Literal.Ball

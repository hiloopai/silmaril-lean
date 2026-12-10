module

public import Silmaril.Numeric.Approx.Ball.Defs
import Silmaril.Numeric.Approx.Core.Thms

/-! Correctness of the mixed-carrier rational membership test. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Ball

open Silmaril.Numeric.Approx

variable {C R X : Type*}

private theorem finite_rat {v : General ℚ} {c : ℝ} (h : toValue v = Value.finite c) :
    ∃ q : ℚ, v = .num (Extended.finite q) ∧ (q : ℝ) = c := by
  rcases v with (_ | (_ | q)) | _
  · exact ((isFinite_iff _).mp ⟨c, h⟩ |>.2.1 rfl).elim
  · exact ((isFinite_iff _).mp ⟨c, h⟩ |>.2.2 rfl).elim
  · exact ⟨q, rfl, Value.finite_inj.mp h⟩
  · cases h

theorem contains_iff [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    [GeneralView X] [GeneralExactView X ℚ] (b : Ball C R) (x : X) :
    b.contains x = true ↔ toValue x ∈ enclose b := by
  change _ ↔ ∃ c r : ℝ, toValue b.center = Value.finite c ∧
    toValue b.radius = Value.finite r ∧ ∃ z : ℝ, dist z c ≤ r ∧ Value.finite z = toValue x
  rw [← GeneralExactView.coherent (κ := ℚ) b.center, ← GeneralExactView.coherent (κ := ℚ) b.radius,
    ← GeneralExactView.coherent (κ := ℚ) x]
  unfold Ball.contains
  generalize toGeneralExact (κ := ℚ) b.center = u
  generalize toGeneralExact (κ := ℚ) b.radius = v
  generalize toGeneralExact (κ := ℚ) x = w
  constructor
  · split
    · rename_i c r z
      intro h
      refine ⟨c, r, rfl, rfl, z, ?_, rfl⟩
      rw [Real.dist_eq]
      exact_mod_cast of_decide_eq_true h
    · simp
  · rintro ⟨c, r, hc, hr, z, hz, he⟩
    obtain ⟨p, rfl, rfl⟩ := finite_rat hc
    obtain ⟨q, rfl, rfl⟩ := finite_rat hr
    obtain ⟨t, rfl, rfl⟩ := finite_rat he.symm
    apply decide_eq_true
    rw [Real.dist_eq] at hz
    exact_mod_cast hz

end Silmaril.Proofs.Numeric.Approx.Ball

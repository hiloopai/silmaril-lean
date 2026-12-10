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

private theorem exact_finite_iff [GeneralView X] [GeneralExactView X ℚ] (x : X) (q : ℚ) :
    toGeneralExact (κ := ℚ) x = .num (Extended.finite q) ↔ toValue x = Value.finite q := by
  rw [← GeneralExactView.coherent (κ := ℚ) x]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    obtain ⟨p, hp, he⟩ := finite_rat h
    exact (Rat.cast_injective he) ▸ hp

theorem ratRadius?_eq_some_iff [GeneralView R] [GeneralExactView R ℚ] (r : R) (q : ℚ) :
    Ball.ratRadius? r = some q ↔ toValue r = Value.finite q ∧ 0 ≤ q := by
  rw [← exact_finite_iff]
  unfold Ball.ratRadius?
  constructor
  · split
    · rename_i p hp
      split
      · rename_i h
        intro he
        exact (Option.some.inj he) ▸ ⟨hp, h⟩
      · simp
    · simp
  · rintro ⟨h, hq⟩
    simp [h, Extended.finite, hq]

theorem toRat?_eq_some_iff [GeneralView C] [GeneralExactView C ℚ]
    [GeneralView R] [GeneralExactView R ℚ] (b : Ball C R) (a : Ball ℚ ℚ) :
    b.toRat? = some a ↔ toValue b.center = Value.finite a.center ∧
      toValue b.radius = Value.finite a.radius ∧ 0 ≤ a.radius := by
  rw [← exact_finite_iff b.center, ← ratRadius?_eq_some_iff]
  unfold Ball.toRat?
  constructor
  · split
    · rename_i c r hc hr
      intro h
      exact (Option.some.inj h) ▸ ⟨hc, hr⟩
    · simp
  · rintro ⟨hc, hr⟩
    rw [hc, hr]
    rfl

end Silmaril.Proofs.Numeric.Approx.Ball

module

public import Silmaril.Numeric.Approx.Literal.Ball.Defs
public import Silmaril.Numeric.Approx.Literal.Thms
public import Silmaril.Numeric.Approx.Ball.Thms
import Silmaril.Proofs.Numeric.Approx.Literal.Ball.Radius

/-! # Certifying a literal enclosure from the center's rounding error -/

public section

namespace Silmaril.Numeric.Approx.Literal

variable {C R : Type*} [GeneralView C] [GeneralView R]

/-- Also applies to a stored radius rounded outward in a different format. -/
theorem contains_ball_iff (l : Literal) {c : C} {r : R} {q t : ℚ}
    (hc : toValue c = Value.finite q) (hr : toValue r = Value.finite t) :
    l.Contains (Ball.mk c r) ↔ |q - l.value| ≤ t :=
  Proofs.Numeric.Approx.Literal.Ball.contains_ball_iff l hc hr

variable [GeneralExactView C ℚ]

theorem ball?_eq_some_iff (l : Literal) (c : C) (b : Ball C ℚ) :
    l.ball? c = some b ↔ ∃ q : ℚ, toValue c = Value.finite q ∧ b = ⟨c, |q - l.value|⟩ :=
  Proofs.Numeric.Approx.Literal.Ball.ball?_eq_some_iff l c b

theorem ball?_eq_none_iff (l : Literal) (c : C) : l.ball? c = none ↔ ¬ IsFinite c :=
  Proofs.Numeric.Approx.Literal.Ball.ball?_eq_none_iff l c

variable {l : Literal} {c : C} {b : Ball C ℚ}

theorem ball?_minimal (h : l.ball? c = some b) (r : ℚ) :
    l.Contains (Ball.mk c r) ↔ b.radius ≤ r := by
  obtain ⟨q, hc, rfl⟩ := (l.ball?_eq_some_iff c b).mp h
  exact l.contains_ball_iff hc rfl

theorem ball?_sound (h : l.ball? c = some b) : b.center = c ∧ 0 ≤ b.radius ∧ l.Contains b := by
  obtain ⟨q, hc, rfl⟩ := (l.ball?_eq_some_iff c b).mp h
  exact ⟨rfl, abs_nonneg _, (l.contains_ball_iff hc rfl).mpr le_rfl⟩

theorem ball?_zero_iff (h : l.ball? c = some b) : b.radius = 0 ↔ l.Contains c := by
  obtain ⟨q, hc, rfl⟩ := (l.ball?_eq_some_iff c b).mp h
  simp [contains_iff, hc, sub_eq_zero]

/-- A finite error theorem certifies both success and a bound on the tight radius. -/
theorem ball?_of_error {q t : ℚ} (hc : toValue c = Value.finite q) (he : |q - l.value| ≤ t) :
    ∃ b, l.ball? c = some b ∧ l.Contains b ∧ b.radius ≤ t := by
  have h := (l.ball?_eq_some_iff c ⟨c, |q - l.value|⟩).mpr ⟨q, hc, rfl⟩
  exact ⟨_, h, (ball?_sound h).2.2, he⟩

end Silmaril.Numeric.Approx.Literal

module

public import Silmaril.Numeric.Approx.Literal.Scalar.Thms
public import Silmaril.Numeric.Unum.TypeIII.Thms

/-! # Literal balls for the Posit Standard (2022) rounding rule -/

public section

namespace Silmaril.Numeric.Approx.Literal

open Unum.TypeIII

variable {n : Nat} (l : Literal) (hn : 2 ≤ n)

/-- The threshold bound includes saturation. No finite-range guard is needed. -/
theorem posit_error :
    Formats.ErrorContract (fun l : Literal => some (Posit.roundRat hn l.value))
      (fun _ => True) value (fun l => Posit.errorBound n l.value) := by
  intro l _
  obtain ⟨q, hq, he⟩ := Posit.roundRat_error hn l.value
  exact ⟨_, q, rfl, (Posit.toRat?_eq_some _ _).mp hq, he⟩

theorem posit_exact_iff :
    l.Contains (Posit.roundRat hn l.value) ↔ Representable (Posit n) (Value.finite l.value) := by
  rw [contains_iff]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨p, hp⟩ => ?_⟩
  rwa [Posit.roundRat_toRat? hn ((p.toRat?_eq_some _).mpr hp)]

variable [NeZero (n - 1)]

theorem posit_notation : (l.notationValue : Posit n) = Posit.roundRat hn l.value := by
  rcases l with ⟨_ | _, m, s, e⟩
  · exact Posit.ofScientific_eq hn m s e
  · exact Posit.neg_ofScientific_eq hn m s e

theorem posit_ball :
    ∃ b, l.ball? (l.notationValue : Posit n) = some b ∧ l.Contains b ∧
      b.radius ≤ Posit.errorBound n l.value := by
  have hn : 2 ≤ n := by have := NeZero.ne (n - 1); omega
  rw [l.posit_notation hn]
  exact l.ball?_of_contract (posit_error hn) trivial

theorem posit_ball_zero_iff {b : Ball (Posit n) ℚ}
    (hb : l.ball? (l.notationValue : Posit n) = some b) :
    b.radius = 0 ↔ Representable (Posit n) (Value.finite l.value) := by
  have hn : 2 ≤ n := by have := NeZero.ne (n - 1); omega
  rw [l.posit_notation hn] at hb
  exact (ball?_zero_iff hb).trans (l.posit_exact_iff hn)

end Silmaril.Numeric.Approx.Literal

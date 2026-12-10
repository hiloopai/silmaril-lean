module

import Silmaril.Numeric.Approx.Literal.Ball.Thms

/-! # Operand signs, exponent signs, exact points and tight balls -/

open Silmaril.Numeric Silmaril.Numeric.Approx

private def tenth : Literal := ⟨true, 1, true, 1⟩

example : (tenth.notationValue : ℚ) = -0.1 := rfl
example : tenth.value = -1 / 10 := by decide +kernel
example : (Literal.mk true 23 false 2).value = -2300 := by decide +kernel
example : (Literal.mk false 23 true 2).value = 23 / 100 := by decide +kernel
example (s t : Bool) (e : Nat) : (Literal.mk s 0 t e).value = 0 :=
  (Literal.value_eq_zero _).mpr rfl

example : Exact.Dyadic.ofRat? tenth.value = none := by decide +kernel
example (l : Literal) : l.Contains l.exact := l.contains_exact

-- Radius zero requires an exact center. A nearby dyadic needs a positive radius.
example : (tenth.ball? tenth.exact).map Ball.radius = some 0 := by decide +kernel
example : (tenth.ball? (Exact.Dyadic.ofScaled (-1) (-3))).map Ball.radius = some (1 / 40) :=
  by decide +kernel
example : ¬ tenth.Contains (Ball.mk (-1 / 8 : ℚ) (1 / 41 : ℚ)) := by
  rw [tenth.contains_ball_iff (q := -1 / 8) (t := 1 / 41) rfl rfl]
  decide +kernel

example (l : Literal) : l.ball? (⊥ : General ℚ) = none := rfl
example (l : Literal) : l.ball? (⊤ : General ℚ) = none := rfl
example (l : Literal) : l.ball? (.nan : General ℚ) = none := rfl

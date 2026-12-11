module

import Silmaril.Numeric.Approx.Literal.DoubleDouble.Thms

/-! # Tight radii for a finite pair, a rounded zero, and rejection -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

private def radius? (l : Literal) : Option ℚ := do
  let x ← (DoubleDouble.Checked.ofRat l.value).value
  let y ← Formats.FiniteDoubleDouble.ofRaw? x
  let b ← l.ball? y
  return b.radius

-- The low word retains a unit that binary64 alone would lose.
example : radius? ⟨true, 9007199254740993, false, 0⟩ = some 0 := by decide +kernel
example : radius? ⟨true, 1, true, 400⟩ = some (1e-400 : ℚ) := by decide +kernel
example : radius? ⟨false, 1, false, 309⟩ = none := by decide +kernel

module

import Silmaril.Numeric.Approx.Complex.Thms
import Silmaril.Numeric.Ieee754.Defs

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example : (1.25e-1 : Rect ℚ) = rect[1 / 8, 0] := by decide +kernel
example : (Rect.imaginary 0.01 : Rect ℚ) = rect[0, 1 / 100] := by decide +kernel
example : (rect[0.1, -2.5] : Rect Binary32).re = 0.1 := rfl
example : (rect[0.25, -0.0] : Rect Binary64).im = -0.0 := rfl

example : (rect[1, 2] : Rect ℚ).scaledMul rect[3, -4] = rect[11, 2] := by decide +kernel
example : (rect[1, 2] : Rect ℚ).scaledDiv? rect[3, -4] = some rect[-1/5, 2/5] := by
  decide +kernel
example : (rect[0, 0] : Rect ℚ).scaledDiv? rect[0, 0] = none := by decide +kernel
example : (rect[.nan, ⊤] : Rect (General ℚ)).finitePair? = none := rfl
example : (rect[⊥, .num (Extended.finite 1)] : Rect (General ℚ)).finitePair? = none := rfl

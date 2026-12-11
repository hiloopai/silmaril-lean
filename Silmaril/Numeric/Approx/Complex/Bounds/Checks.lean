module

import Silmaril.Numeric.Approx.Complex.Bounds.Thms

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example : Rect.contains ⟨rect[1, -1], 5⟩ rect[4, 3] = true := by decide +kernel
example : Rect.contains ⟨rect[0, 0], 1⟩ rect[1, 1] = false := by decide +kernel
example : Rect.contains ⟨rect[0, 0], -1⟩ rect[0, 0] = false := by decide +kernel

example : (Rect.f32 rect[1.25, -0.0]).exact? (κ := ℚ) = some rect[5/4, 0] := by
  decide +kernel
example : (Rect.f64 rect[0.5, -0.25]).exact? (κ := ℚ) = some rect[1/2, -1/4] := by
  decide +kernel
example : Rect.containsFinite (Ball.mk (rect[1.0, 0.5] : Rect Decimal32) (1/2 : ℚ))
    (rect[1, 1] : Rect Binary16) = true := by decide +kernel

-- In E5M2 the naive denominator overflows for 256 and rounds to zero
-- for the least subnormal. Neither loss occurs on the exact path.
private def selfDiv (x : Float8E5M2) :=
  Rect.Op.div.run? .e5m2 .nearestTiesToEven rect[x, x] rect[x, x]

example : ((256 : Float8E5M2) * 256).datum = .inf false := by decide +kernel
example : selfDiv 256 = some rect[.pure 1, .pure 0] := by decide +kernel
example : ((⟨1⟩ : Float8E5M2) * ⟨1⟩).datum = .fin false 0 := by decide +kernel
example : selfDiv ⟨1⟩ = some rect[.pure 1, .pure 0] := by decide +kernel
example : selfDiv 0 = none := by decide +kernel
example : selfDiv ⟨0x7c⟩ = none := by decide +kernel
example : selfDiv ⟨0x7e⟩ = none := by decide +kernel

example : Rect F32 := Rect.f32 rect[1.25, -0.0]
example : Ball (Rect F64) ℚ := ⟨Rect.f64 rect[1.0, -2.0], 0.125⟩
example : Option (Rect (Result Binary64)) :=
  Rect.Op.div.run? .binary64 .nearestTiesToEven
    (rect[1.25, -2.5] : Rect Decimal32) rect[0.5, 0.25]

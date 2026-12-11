module

import Silmaril.Numeric.Approx.Complex.Profiles.Thms

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

-- A negative signaling NaN next to negative infinity. Projection uses
-- the stored sign of the NaN, which the numerical view forgets.
private def mixed : Rect Binary32 := rect[⟨0xff800000⟩, ⟨0xff800001⟩]

example : mixed.im.datum = .nan true := by decide +kernel
example : mixed.sphere = .infinity := by decide +kernel
example : mixed.exact? (κ := ℚ) = none := by decide +kernel
example : mixed.cproj = rect[⟨0x7f800000⟩, ⟨0x80000000⟩] := by decide +kernel
example : (mixed.scalarMul 1).sphere = .nan := by decide +kernel
example : mixed.sphere.mul (1 : Rect Binary32).sphere = .infinity := by decide +kernel
example : (rect[⟨0x7ff0000000000001⟩, -0.0] : Rect Binary64).cproj =
    rect[⟨0x7ff0000000000001⟩, -0.0] := by decide +kernel

example : Rect.Sphere.div (.finite 0) (.finite 0) = .nan := by decide +kernel
example : Rect.Sphere.div (.finite 1) (.finite 0) = .infinity := by decide +kernel
example : Rect.Sphere.div .infinity .infinity = .nan := rfl
example : Rect.Sphere.mul (.finite 0) .infinity = .nan := by decide +kernel

-- Both inputs have the same complex observation. The lower lip
-- produces the conjugate root.
private def upper : Rect Binary32 := rect[-4, 0]
private def lower : Rect Binary32 := rect[-4, -0.0]

example : upper.sphere = lower.sphere := by decide +kernel
example : upper.axisSqrt? = some rect[0, 2] := by decide +kernel
example : lower.axisSqrt? = some rect[0, -2] := by decide +kernel
example : (rect[-0.0, -0.0] : Rect Binary32).axisSqrt? = some rect[0, -0.0] := by decide +kernel
example : (rect[4, -0.0] : Rect Binary32).axisSqrt? = some rect[2, -0.0] := by decide +kernel
example : (rect[4, 1] : Rect Binary32).axisSqrt? = none := by decide +kernel

-- Rounded scalar products lose a residual through cancellation.
private def x : Rect Float8E5M2 := rect[1.25, 1.5]
private def y : Rect Float8E5M2 := rect[1.25, 1]

example : (x.scalarMul y).re = 0 := by decide +kernel
example : (x.sphere.mul y.sphere).round .e5m2 .nearestTiesToEven =
    .finite rect[1/16, 3] := by decide +kernel

private def large : Rect Float8E5M2 := rect[256, 256]

example : (large.scalarDiv large).sphere = .nan := by decide +kernel
example : (large.sphere.div large.sphere).round .e5m2 .nearestTiesToEven =
    .finite 1 := by decide +kernel

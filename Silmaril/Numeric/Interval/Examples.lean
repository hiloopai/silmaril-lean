module

import Silmaril.Numeric.Interval.Defs

/-! # Executable endpoint and conversion checks -/

open Silmaril.Numeric Ieee754 Interval

example : ofBounds (⟨0x7f800001#_⟩ : Binary32) 0 = .invalid := by decide +kernel
example : ofBounds (1 : Binary64) 0 = .empty := by decide +kernel
example : ofBounds (0 : Binary32) (-0) = .cc 0 (-0) := by decide +kernel
example : (entire .binary64).to32 = entire .binary32 := by decide +kernel
example : (ofBounds (-0 : Binary32) 0).to64 = .cc (-0) 0 := by decide +kernel

-- Half a binary32 subnormal step, represented exactly in binary64.
example : (ofBounds (⟨0x3690000000000000#_⟩ : Binary64) ⟨0x3690000000000000#_⟩).to32 =
    .cc ⟨0#_⟩ ⟨1#_⟩ := by decide +kernel

example : ofRat .binary32 (2 ^ 128) (2 ^ 128) =
    .cc ⟨0x7f7fffff#_⟩ ⟨0x7f800000#_⟩ := by decide +kernel
example : ofBall .binary64 (Approx.Ball.mk (1 : Binary32) (-1 : Binary32)) = .invalid := by
  decide +kernel
example : ofBall .binary32 (Approx.Ball.mk (1 : Binary64) (2 : Binary64)) =
    .cc (-1) 3 := by decide +kernel

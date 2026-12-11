module

import Silmaril.Numeric.Interval.Storage.Defs

/-! # Midpoint displacement, exact storage and rejection -/

open Silmaril.Numeric Ieee754 Interval

-- The halfway midpoint rounds down to 1. A half-ulp radius would miss the upper endpoint.
private def adjacent : Interval32 := cc 1 ⟨0x3f800001#_⟩

example : (adjacent.toBinaryBall? .binary32).map (fun b => (b.center, b.radius)) =
    some (1, ⟨0x34000000#_⟩) := by decide +kernel
example : (adjacent.toBinaryBall? .binary64).map (fun b => (b.center, b.radius)) =
    some (⟨0x3ff0000010000000#_⟩, ⟨0x3e70000000000000#_⟩) := by decide +kernel

-- A binary32 interval can be wider after going through a stored ball.
example : (adjacent.toBinaryBall? .binary32).map (ofBall .binary32) =
    some (cc ⟨0x3f7ffffe#_⟩ ⟨0x3f800001#_⟩) := by decide +kernel
example : (adjacent.toBinaryBall? .binary64).map (ofBall .binary32) = some adjacent := by
  decide +kernel

-- Midpoint overflow and radius overflow are independently rejected.
private def large : Binary64 := ⟨0x47f0000000000000#_⟩

example : ((cc large large).toBinaryBall? .binary32).isNone := by decide +kernel
example : ((cc (-large) large).toBinaryBall? .binary32).isNone := by decide +kernel
example : ((entire .binary32).toBinaryBall? .binary64).isNone := by decide +kernel

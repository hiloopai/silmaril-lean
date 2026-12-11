module

import Silmaril.Numeric.Interval.Arithmetic.Defs

/-! # Directed arithmetic and the diagonal at gradual underflow -/

open Silmaril.Numeric Ieee754 Interval

example : (cc (-1) 3 : Interval32).mul (cc (-4) 2) = cc (-12) 6 := by decide +kernel
example : (cc 1 4 : Interval64).sub (cc (-1) 2) = cc (-1) 5 := by decide +kernel
example : (cc 1 1 : Interval32).div (cc (-3) (-3)) =
    cc ⟨0xbeaaaaab#_⟩ ⟨0xbeaaaaaa#_⟩ := by decide +kernel
example : (cc 1 1 : Interval64).div (cc (-0) 2) = entire .binary64 := by decide +kernel
example : (cc 1 1 : Interval64).add (cc (-1) (-1)) = cc (-0) 0 := by decide +kernel
example : (cc (-3) 2 : Interval32).sqrt = cc 0 ⟨0x3fb504f4#_⟩ := by decide +kernel
example : (cc (-2) (-1) : Interval64).sqrt = .empty := by decide +kernel
example : (entire .binary64).sqrt = cc 0 (infinity .binary64 false) := by decide +kernel
example : (cc 0 0 : Interval32).mul (entire .binary32) = entire .binary32 := by decide +kernel
example : (empty : Interval32).add (cc ⟨0x7fc00000#_⟩ 1) = invalid := by decide +kernel

-- The product of two independent points can be negative. The square cannot.
-- Both nonzero corner magnitudes lie strictly below one subnormal step.
private def tiny32 : Interval32 := cc ⟨0x80000001#_⟩ ⟨1#_⟩
private def tiny64 : Interval64 := cc ⟨0x8000000000000001#_⟩ ⟨1#_⟩

example : tiny32.mul tiny32 = tiny32 := by decide +kernel
example : tiny32.square = cc 0 ⟨1#_⟩ := by decide +kernel
example : tiny64.mul tiny64 = tiny64 := by decide +kernel
example : tiny64.square = cc 0 ⟨1#_⟩ := by decide +kernel

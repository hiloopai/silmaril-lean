module

import Silmaril.X86.Intrinsics.Interval.Defs

/-! # Packed XMM interval addition -/

open Silmaril.Numeric Ieee754 Silmaril.X86.Intrinsics.IntervalAdd

-- Cancellation distinguishes the signs of the delivered zeros.
example : add pd (.cc 1 1) (.cc (-1) (-1)) = .pure (.cc (-0) 0) := by decide +kernel
example : add ps (.cc (-0) 0) (.cc (-0) 0) = .pure (.cc (-0) 0) := by decide +kernel

-- Adding the minimum subnormal displaces both exact endpoints off the grid.
example : add ps (.cc (-1) 1) (.cc ⟨1#_⟩ ⟨1#_⟩) =
    ⟨.cc (-1) ⟨0x3f800001#_⟩, { inexact := true }⟩ := by decide +kernel
example : add pd (.cc (-1) 1) (.cc ⟨1#_⟩ ⟨1#_⟩) =
    ⟨.cc (-1) ⟨0x3ff0000000000001#_⟩, { inexact := true }⟩ := by decide +kernel

private def largest : Binary32 := ⟨0x7f7fffff#_⟩

example : add ps (.cc largest largest) (.cc largest largest) =
    ⟨.cc largest ⟨0x7f800000#_⟩, { overflow := true, inexact := true }⟩ := by decide +kernel
example : add pd (.cc ⟨0x7ff0000000000001#_⟩ 1) .empty = .pure .invalid := by decide +kernel
example : add ps (.entire .binary32) (.cc 0 1) = .pure (.entire .binary32) := by decide +kernel

private def env : Environment := { rounding := .towardPositive, flags := { underflow := true } }

example : checked ps env true false false (.cc 1 1) (.cc ⟨1#_⟩ ⟨1#_⟩) =
    some (.cc 1 ⟨0x3f800001#_⟩, { env with flags := { underflow := true, inexact := true } }) := by
  decide +kernel
example : checked pd env false false false .empty .empty = none := by decide +kernel
example : checked pd env true true false .empty .empty = none := by decide +kernel
example : checked ps env true false true .empty .empty = none := by decide +kernel
example : checked ps {} true false false .empty .empty = none := by decide +kernel

module

import Silmaril.X86.Intrinsics.Move.Thms

open Silmaril.X86.Intrinsics

private theorem d : Words 128 .dword := Words.ofWidth .xmm .dword
private theorem z : Words 512 .dword := Words.ofWidth .zmm .dword

-- Select the second source dword, insert into slot two, then zero the same slot.
example : Move.insertPS 0x64 7 (42 <<< 32) = 7 := by decide +kernel

example : Move.extractBlock z d 255 (42 <<< 384) = 42 ∧
    Move.insertBlock z d 3 1 42 2 (.merge 4096) = (42 <<< 384 ||| 2) := by decide +kernel

-- The mask applies only to the scalar low word. No NaN quieting.
example : Move.scalar (FP.ph .xmm) 0x7c010000 0x7c03 7 (.merge 2) = 0x7c010007 :=
  by decide +kernel

-- Inactive earlier inputs contribute to a later active conflict result.
example : d.conflict 0 0 (.zero 4) = 3 <<< 64 ∧
    d.intersect 0x200000001 1 = (13, 15) := by decide +kernel

example : Words.multiShift .xmm 63 1 0 (.zero 1) = 2 ∧
    Words.shuffleBits .xmm (1 <<< 63) 63 = 1 := by decide +kernel

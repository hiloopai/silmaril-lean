module

import Silmaril.X86.Intrinsics.Interval.Vec.Thms

/-! # Whole XMM images and individual flags -/

open Silmaril.Numeric Ieee754 Silmaril.X86.Intrinsics.IntervalAdd

-- [−1, 1] + [0, minSubnormal]. Only the three upper slots are inexact.
private def r32 : Vec (Result Binary32) 4 := upward ps (-1) 1 0 ⟨1#_⟩

example : ps.fp.lanes.packVec Binary.bits (Vec.IEEE.values r32) =
    0x3f8000013f8000013f8000013f800000#128 := by decide +kernel
example : Vec.IEEE.flags r32 0 = {} ∧ Vec.IEEE.flags r32 1 = { inexact := true } ∧
    Vec.IEEE.flags r32 2 = { inexact := true } ∧ Vec.IEEE.flags r32 3 = { inexact := true } := by
  decide +kernel

-- [1, 2] + [−1, 3]. The low slot stores +0, which decodes to −0.
private def r64 : Vec (Result Binary64) 2 := upward pd 1 2 (-1) 3

example : pd.fp.lanes.packVec Binary.bits (Vec.IEEE.values r64) =
    0x40140000000000000000000000000000#128 := by decide +kernel
example : Vec.IEEE.flags r64 0 = {} ∧ Vec.IEEE.flags r64 1 = {} := by decide +kernel

-- No concrete encoding or evaluation is needed to recover the upper scalar flag set.
example {F : Std.Interchange} (p : Slots F) (l u v w : Binary F) :
    Vec.IEEE.flags (upward p l u v w) p.upper = (Binary.addWith .towardPositive u w).flags := by
  simp only [devectorize, Ne.symm p.distinct, ↓reduceIte]

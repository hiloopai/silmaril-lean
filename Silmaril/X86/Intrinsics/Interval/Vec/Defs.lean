module

public import Silmaril.X86.Intrinsics.Interval.Defs
public import Silmaril.Numeric.Vec.IEEE.Defs
public import Silmaril.X86.Datatype.Vec.Defs

/-! # Portable lane expression for one reflected interval sum -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.IntervalAdd

open Numeric Numeric.Ieee754

variable {F : Std.Interchange}

/-- The same slot assignment as `encode`, without a register image. -/
def endpoints (p : Slots F) (lo hi : Binary F) : Vec (Binary F) (128 / (F.w + F.t + 1)) :=
  fun k => if k = p.lower then -lo else hi

/-- All lanes active, with a single supplied direction and unsuppressed IEEE flags. -/
def upward (p : Slots F) (l u v w : Binary F) :=
  Vec.IEEE.add .towardPositive (endpoints p l u) (endpoints p v w)

end Silmaril.X86.Intrinsics.IntervalAdd

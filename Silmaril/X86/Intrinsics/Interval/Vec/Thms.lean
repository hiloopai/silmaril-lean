module

public import Silmaril.X86.Intrinsics.Interval.Vec.Defs
public import Silmaril.X86.Intrinsics.Interval.Thms
public import Silmaril.Numeric.Vec.IEEE.Thms
public import Silmaril.X86.Datatype.Vec.Thms
import Silmaril.Proofs.X86.Intrinsics.Interval.Vec

/-! # Devectorizing a finite XMM interval addition -/

public section

namespace Silmaril.X86.Intrinsics.IntervalAdd

open Numeric Numeric.Ieee754

variable {F : Std.Interchange} (p : Slots F)

theorem encode_eq_packVec (l u : Binary F) :
    encode p l u = p.fp.lanes.packVec Binary.bits (endpoints p l u) := rfl

@[devectorize] theorem upward_apply (l u v w : Binary F) (k : p.fp.Index) :
    upward p l u v w k = if k = p.lower then Binary.addWith .towardPositive (-l) (-v)
      else Binary.addWith .towardPositive u w := by
  simp only [upward, devectorize, endpoints]
  split <;> rfl

variable {l u v w : Binary F} {ab cd : ℚ × ℚ}

/-- Full register and per-lane flags. Finite inputs exclude NaN delivery even on overflow. -/
theorem arith_eq_upward (hi : Interval.finiteBounds? l u = some ab)
    (hj : Interval.finiteBounds? v w = some cd) :
    let r := upward p l u v w
    p.fp.arith .add (.supplied .towardPositive) (encode p l u) (encode p v w) =
      ⟨p.fp.lanes.packVec Binary.bits (Vec.IEEE.values r), Vec.IEEE.flags r⟩ :=
  Proofs.X86.Intrinsics.IntervalAdd.arith_eq_upward p hi hj

/-- Decode the portable result and union its lane flags to recover the two directed sums. -/
theorem upward_eq_scalar (hi : Interval.finiteBounds? l u = some ab)
    (hj : Interval.finiteBounds? v w = some cd) :
    let r := upward p l u v w
    let out := Output.mk (p.fp.lanes.packVec Binary.bits (Vec.IEEE.values r)) (Vec.IEEE.flags r)
    Result.mk (decode p out.value) out.raised = scalar l u v w := by
  have h := packed_eq_scalar p hi hj
  simpa only [packed, arith_eq_upward p hi hj] using h

end Silmaril.X86.Intrinsics.IntervalAdd

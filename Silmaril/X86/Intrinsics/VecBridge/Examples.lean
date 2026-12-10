module

import Silmaril.X86.Intrinsics.VecBridge.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric Silmaril.Numeric.Ieee754

-- Project a whole packed expression under an arbitrary portable reindexing.
example {bits n F} (p : FP bits F) (rc : RoundingMode) (x y z : BitVec bits)
    (indices : Fin n → p.Index) (i : Fin n) :
    Vec.gather indices (p.read (p.arith .add (.supplied rc)
      (p.arith .mul (.supplied rc) x y).value z).value) i =
      (FP.Op.add.eval rc
        (FP.Op.mul.eval rc (p.read x (indices i)) (p.read y (indices i))).value
        (p.read z (indices i))).value := by
  simp only [devectorize]

-- This signaling NaN is outside the guard. Its bits survive merging.
private theorem ps : FP 128 .binary32 := FP.ps .xmm

example : (ps.arith .add (.supplied .towardPositive)
    0x7f8000013f800000 0x33800000 .packed (.merge 1)).value =
    0x7f8000013f800001 := by decide +kernel

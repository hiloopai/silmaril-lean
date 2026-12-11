module

import Silmaril.X86.Datatype.Vec.Thms
import Silmaril.X86.Datatype.Catalog.Thms

open Silmaril.Numeric Silmaril.X86.Datatype

-- The catalog's codecs cover every storage slot, whether or not the slot is active.
example (l : Layout) (s : Signedness) (x : BitVec l.bits) :
    l.lanes.packVec (l.scalar.toBits s) (l.lanes.unpackVec (l.scalar.ofBits s) x) = x :=
  l.lanes.packVec_unpackVec _ _ x (l.scalar.toBits_ofBits s)

example (l : Layout) (s : Signedness) (v : Vec (l.scalar.Storage s) (l.bits / l.scalar.width)) :
    l.lanes.unpackVec (l.scalar.ofBits s) (l.lanes.packVec (l.scalar.toBits s) v) = v :=
  l.lanes.unpackVec_packVec _ _ v (l.scalar.ofBits_toBits s)

example (l : Layout) (s : Signedness) (x : BitVec l.bits)
    (v : Vec (l.scalar.Storage s) (l.bits / l.scalar.width))
    (i : l.lanes.Index) (hi : l.active ≤ i.val) :
    let y := l.lanes.writeVec (l.scalar.toBits s) (fun j => decide (j.val < l.active)) x v
    l.lanes.get y i = l.lanes.get x i := by
  simp only [devectorize, decide_eq_true_eq, Nat.not_lt.mpr hi, ↓reduceIte]

private theorem pair : Packed 64 32 := ⟨by decide, by decide⟩
private def input := 0x7F80004280000000#64
private def floats : Vec Ieee754.Binary32 2 := pair.unpackVec (Scalar.single.ofBits .unsigned) input

-- Update the negative zero and preserve the high signaling NaN, payload included.
example : (floats 0).bits = 0x80000000#_ ∧ (floats 1).bits = 0x7F800042#_ ∧
    pair.writeVec (Scalar.single.toBits .unsigned) (fun i => i.val == 0) input
      (Vec.broadcast (1 : Ieee754.Binary32)) = 0x7F8000423F800000#64 := by decide +kernel

private theorem triples : Packed 9 3 := ⟨by decide, by decide⟩

example : triples.packVec id (Vec.gather Fin.rev (triples.unpackVec id 0b001010111#9)) =
    0b111010001#9 := by decide +kernel

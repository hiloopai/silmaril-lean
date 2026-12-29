module

public import Silmaril.Prelude.TaggedSegments.Arithmetic
public import Silmaril.Prelude.PossibleString.PackedSlice.Thms

@[expose] public section

namespace Silmaril.Proofs.Prelude.TaggedSegments

open Silmaril.TaggedSegments

theorem arithmeticLeaf_getByte {n off len : Nat}
    (payload : Payload PackedLeaves Unit Unit (.leaf none none n))
    (hfit : off + len ≤ n) (result : PackedNat (8 * len))
    (h : Segment.packedSliceArithmeticPayload
      (.leaf none none n) payload off len = some result) {i : Nat} (hi : i < len) :
    result.getByte i = PackedNat.getByte (Segment.packedValueArithmetic payload) (off + i) := by
  have hfit' := hfit
  let value := Segment.packedValueArithmetic payload
  simp only [Segment.packedSliceArithmeticPayload] at h
  change PackedNat (8 * n) at payload
  split at h
  · have hres := Option.some.inj h
    cases hres
    exact Silmaril.PossibleString.PackedSlice.getByte_sub value hi (by omega)
  · contradiction

end Silmaril.Proofs.Prelude.TaggedSegments


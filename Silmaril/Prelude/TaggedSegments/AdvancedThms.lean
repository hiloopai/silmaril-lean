module

public import Silmaril.Prelude.TaggedSegments.Advanced
import Silmaril.Proofs.Prelude.TaggedSegments.Advanced

@[expose] public section

namespace Silmaril.TaggedSegments

theorem Segment.sliceBytes?_eq_some_iff {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) (off len : Nat) (bs : List UInt8) :
    segment.sliceBytes? off len = some bs ↔
      off + len ≤ n ∧ bs = (segment.bytes.drop off).take len :=
  Proofs.Prelude.TaggedSegments.sliceBytes?_eq_some_iff segment off len bs

theorem Segment.splitBytes?_eq_some_iff {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) (cut : Nat) (left right : List UInt8) :
    segment.splitBytes? cut = some (left, right) ↔
      cut ≤ n ∧ left = segment.bytes.take cut ∧ right = segment.bytes.drop cut :=
  Proofs.Prelude.TaggedSegments.splitBytes?_eq_some_iff segment cut left right

theorem Segment.packedSlice?_bytes {Ann Tag : Type} {n len off : Nat}
    (segment : PackedSegment Ann Tag n) (result : PackedNat (8 * len))
    (h : segment.packedSlice? off len = some result) :
    result.toListLE = (segment.bytes.drop off).take len :=
  Proofs.Prelude.TaggedSegments.packedSlice?_bytes segment result h

theorem Segment.packedSplitAt?_bytes {Ann Tag : Type} {n cut : Nat}
    (segment : PackedSegment Ann Tag n) (left : PackedNat (8 * cut))
    (right : PackedNat (8 * (n - cut)))
    (h : segment.packedSplitAt? cut = some (left, right)) :
    left.toListLE = segment.bytes.take cut ∧ right.toListLE = segment.bytes.drop cut :=
  Proofs.Prelude.TaggedSegments.packedSplitAt?_bytes segment left right h

end Silmaril.TaggedSegments


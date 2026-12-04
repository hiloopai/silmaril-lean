module

public import Silmaril.Prelude.TaggedSegments.Arithmetic

@[expose] public section

namespace Silmaril.TaggedSegments

example {Ann Tag : Type} {n : Nat} (segment : PackedSegment Ann Tag n)
    (off len : Nat) :
    segment.packedSliceArithmetic? off len =
      segment.packedSliceArithmetic? off len := rfl

end Silmaril.TaggedSegments


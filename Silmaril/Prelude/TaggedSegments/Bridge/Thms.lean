module

public import Silmaril.Prelude.TaggedSegments.Bridge.Defs
public import Silmaril.Prelude.TaggedSegments.Thms
import Silmaril.Proofs.Prelude.TaggedSegments.Bridge

@[expose] public section

namespace Silmaril.TaggedSegments

universe u

def packedCodec : TBytesCodec PackedLeaves where
  value x := by
    change PackedNat (8 * _) at x
    exact x.val
  bytes_eq x := by
    change PackedNat (8 * _) at x
    change KBytes.unpack _ x.val = KBytes.unpack ((8 * _) / 8) x.val
    congr 1
    omega

theorem Segment.bytes_toTBytes {F : LeafFamily} {Ann Tag : Type u} {n : Nat}
    (codec : TBytesCodec F) (segment : Segment F Ann Tag n) :
    (segment.toTBytes codec).bytes = segment.bytes :=
  Proofs.Prelude.TaggedSegments.bytes_toTBytes codec segment

theorem Segment.packed_bytes_toTBytes {Ann Tag : Type} {n : Nat}
    (segment : PackedSegment Ann Tag n) :
    (segment.toTBytes packedCodec).bytes = segment.bytes :=
  Segment.bytes_toTBytes packedCodec segment

end Silmaril.TaggedSegments


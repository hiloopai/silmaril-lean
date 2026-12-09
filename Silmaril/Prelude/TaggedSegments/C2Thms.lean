module

public import Silmaril.Prelude.TaggedSegments.C2
import Silmaril.Proofs.Prelude.TaggedSegments.C2

@[expose] public section

namespace Silmaril.TaggedSegments

theorem segmentSigmaEquiv_roundtrip {F : LeafFamily.{0}} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) :
    (segmentSigmaEquiv n segment).2 = segment.payload :=
  Proofs.Prelude.TaggedSegments.segmentSigmaEquiv_roundtrip segment

theorem byteSigmaEquiv_bytes {F : LeafFamily.{0}} {Ann Tag : Type} {n : Nat}
    (iso : ByteLeafIso F) (segment : Segment F Ann Tag n) :
    Segment.bytesPayload (F := ByteLeaves) (byteSigmaEquiv n iso segment).1
        (byteSigmaEquiv n iso segment).2 = segment.bytes :=
  Proofs.Prelude.TaggedSegments.byteSigmaEquiv_bytes iso segment

end Silmaril.TaggedSegments


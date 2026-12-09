module

public import Silmaril.Prelude.TaggedSegments.C2

@[expose] public section

namespace Silmaril.Proofs.Prelude.TaggedSegments

open Silmaril.TaggedSegments

theorem segmentSigmaEquiv_roundtrip {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) :
    (segmentSigmaEquiv n segment).2 = segment.payload := rfl

theorem byteSigmaEquiv_bytes {F : LeafFamily.{0}} {Ann Tag : Type} {n : Nat}
    (iso : ByteLeafIso F) (segment : Segment F Ann Tag n) :
    Segment.bytesPayload (F := ByteLeaves) (byteSigmaEquiv n iso segment).1
        (byteSigmaEquiv n iso segment).2 = segment.bytes := by
  exact Segment.bytes_sigmaPayloadEquiv iso.toLeafIso ⟨segment.layout, segment.payload⟩

end Silmaril.Proofs.Prelude.TaggedSegments


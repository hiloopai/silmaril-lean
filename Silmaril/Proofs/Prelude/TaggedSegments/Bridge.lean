module

public import Silmaril.Prelude.TaggedSegments.Bridge.Defs

@[expose] public section

namespace Silmaril.Proofs.Prelude.TaggedSegments

open Silmaril.TaggedSegments

universe u

theorem bytes_toTBytesPayload {F : LeafFamily} {Ann Tag : Type u}
    (codec : TBytesCodec F) :
    {n : Nat} → (layout : Layout Ann Tag n) → (payload : Payload F Ann Tag layout) →
      (Segment.toTBytesPayload codec layout payload).bytes =
        Segment.bytesPayload layout payload
  | _, .empty, _ => rfl
  | _, .leaf _ tag size, payload => by
      by_cases h : 0 < size
      · simp [Segment.toTBytesPayload, Segment.bytesPayload, TBytes.bytes, h,
          codec.bytes_eq payload]
      · have hz : size = 0 := Nat.eq_zero_of_not_pos h
        subst size
        have hlen := LeafFamily.length_bytes F payload
        have hempty : LeafFamily.bytes F payload = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using hlen)
        simp [Segment.toTBytesPayload, Segment.bytesPayload, TBytes.bytes, h, hempty]
  | _, .node _ left right, payload => by
      simp only [Segment.toTBytesPayload, TBytes.bytes, Segment.bytesPayload]
      rw [bytes_toTBytesPayload codec left payload.1,
        bytes_toTBytesPayload codec right payload.2]

theorem bytes_toTBytes {F : LeafFamily} {Ann Tag : Type u} {n : Nat}
    (codec : TBytesCodec F) (segment : Segment F Ann Tag n) :
    (segment.toTBytes codec).bytes = segment.bytes :=
  bytes_toTBytesPayload codec segment.layout segment.payload

end Silmaril.Proofs.Prelude.TaggedSegments


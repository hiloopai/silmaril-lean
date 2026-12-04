module

public import Silmaril.Prelude.TaggedSegments.Defs
public import Silmaril.Prelude.Bytes.Tagged.Defs

/-! # One-way bridge to `TBytes`

The bridge is deliberately codec-parameterized. A leaf family can enter `TBytes` only when it
provides a natural-number representation whose `KBytes.unpack` bytes agree with its own codec.
Annotations remain in the source layout and are not serialized into `TBytes`. A zero-sized
explicit leaf maps to `TBytes.empty`, since `TBytes` reserves its leaf constructor for positive
widths.
-/

@[expose] public section

namespace Silmaril.TaggedSegments

universe u

structure TBytesCodec (F : LeafFamily) where
  value : {n : Nat} → LeafFamily.Leaf F n → Nat
  bytes_eq : {n : Nat} → (x : LeafFamily.Leaf F n) →
    KBytes.unpack n (value x) = LeafFamily.bytes F x

namespace Segment

variable {F : LeafFamily} {Ann Tag : Type u} {n : Nat}

def toTBytesPayload (codec : TBytesCodec F) : {n : Nat} →
    (layout : Layout Ann Tag n) → Payload F Ann Tag layout → TBytes (Option Tag) n
  | _, .empty, _ => .empty
  | _, .leaf _ tag size, payload =>
      if h : 0 < size then .leaf tag size (codec.value payload) h
      else (Nat.eq_zero_of_not_pos h) ▸ .empty
  | _, .node _ left right, payload =>
      .node none (toTBytesPayload codec left payload.1) (toTBytesPayload codec right payload.2)

def toTBytes (codec : TBytesCodec F) (segment : Segment F Ann Tag n) : TBytes (Option Tag) n :=
  toTBytesPayload codec segment.layout segment.payload

end Segment

end Silmaril.TaggedSegments


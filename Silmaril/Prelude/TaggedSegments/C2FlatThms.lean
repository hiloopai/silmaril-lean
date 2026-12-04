module

public import Silmaril.Prelude.TaggedSegments.C2Flat

@[expose] public section

namespace Silmaril.TaggedSegments

theorem sizedAppendEquiv_bytes {m k : Nat} (left : Sized m) (right : Sized k) :
    (sizedAppendEquiv m k (left, right)).1 = left.1 ++ right.1 := rfl

theorem flatPayloadEquiv_val :
    {n : Nat} → {Ann Tag : Type} → (l : Layout Ann Tag n) →
      (p : Payload ByteLeaves Ann Tag l) →
      (flatPayloadEquiv l p).val = Segment.bytesPayload l p
  | _, _, _, .empty, p => by
      cases p
      unfold flatPayloadEquiv
      rfl
  | _, _, _, .leaf _ _ _, p => by
      unfold flatPayloadEquiv
      rfl
  | _, _, _, .node _ left right, p => by
      simp only [flatPayloadEquiv, flatProdEquiv, Segment.bytesPayload]
      change (sizedAppendEquiv _ _
        (flatPayloadEquiv left p.1, flatPayloadEquiv right p.2)).val = _
      rw [sizedAppendEquiv_bytes]
      rw [flatPayloadEquiv_val left p.1, flatPayloadEquiv_val right p.2]

theorem flatByteSigmaEquiv_bytes {F : LeafFamily.{0}} {Ann Tag : Type} {n : Nat}
    (iso : ByteLeafIso F) (segment : Segment F Ann Tag n) :
    (flatByteSigmaEquiv n iso segment).2.1 = segment.bytes := by
  let x := byteSigmaEquiv n iso segment
  calc
    (flatByteSigmaEquiv n iso segment).2.1 =
        (flatPayloadEquiv x.1 x.2).val := rfl
    _ = Segment.bytesPayload (F := ByteLeaves) x.1 x.2 :=
      flatPayloadEquiv_val x.1 x.2
    _ = segment.bytes := byteSigmaEquiv_bytes iso segment

end Silmaril.TaggedSegments


module

public import Silmaril.Prelude.TaggedSegments.C2FlatThms

@[expose] public section

namespace Silmaril.TaggedSegments

def flatLeaf {n : Nat} (tag : Option Nat) (payload : LeafFamily.Leaf ByteLeaves n) :
    Segment ByteLeaves Unit Nat n :=
  ⟨.leaf (some ()) tag n, payload⟩

def mixedFlatSegment : Segment ByteLeaves Unit Nat 2 :=
  Segment.fuse none
    (flatLeaf (n := 0) (some 1) ⟨[], by decide⟩)
    (Segment.fuse (some ())
      (flatLeaf (n := 1) (some 2) ⟨[0x11], by decide⟩)
      (flatLeaf (n := 1) (some 3) ⟨[0x22], by decide⟩))

def flatByteIdentityIso : ByteLeafIso ByteLeaves where
  equiv _ := Equiv.refl _
  bytes_eq _ := rfl

example : (flatByteSigmaEquiv 2 flatByteIdentityIso mixedFlatSegment).1 =
    mixedFlatSegment.layout := rfl

example : (flatByteSigmaEquiv 2 flatByteIdentityIso).symm
    (flatByteSigmaEquiv 2 flatByteIdentityIso mixedFlatSegment) = mixedFlatSegment :=
  (flatByteSigmaEquiv 2 flatByteIdentityIso).left_inv mixedFlatSegment

example :
    (flatPayloadEquiv mixedFlatSegment.layout mixedFlatSegment.payload).val =
      mixedFlatSegment.bytes := by
  exact flatPayloadEquiv_val mixedFlatSegment.layout mixedFlatSegment.payload

example :
    (flatByteSigmaEquiv 2 flatByteIdentityIso mixedFlatSegment).2.1 =
      mixedFlatSegment.bytes :=
  flatByteSigmaEquiv_bytes flatByteIdentityIso mixedFlatSegment

example {n : Nat} (segment : PackedSegment Unit Nat n) :
    (packedFlatByteSigmaEquiv n).symm
      (packedFlatByteSigmaEquiv n segment) = segment :=
  (packedFlatByteSigmaEquiv n).left_inv segment

end Silmaril.TaggedSegments


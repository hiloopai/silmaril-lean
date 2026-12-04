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

def byteIdentityIso : ByteLeafIso ByteLeaves where
  equiv _ := Equiv.refl _
  bytes_eq _ := rfl

example : (flatByteSigmaEquiv 2 byteIdentityIso mixedFlatSegment).1 =
    mixedFlatSegment.layout := rfl

example : (flatByteSigmaEquiv 2 byteIdentityIso).symm
    (flatByteSigmaEquiv 2 byteIdentityIso mixedFlatSegment) = mixedFlatSegment :=
  (flatByteSigmaEquiv 2 byteIdentityIso).left_inv mixedFlatSegment

end Silmaril.TaggedSegments


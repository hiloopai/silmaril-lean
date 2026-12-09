module

public import Silmaril.Prelude.TaggedSegments.C2Thms

@[expose] public section

namespace Silmaril.TaggedSegments

def byteIdentityIso : ByteLeafIso ByteLeaves where
  equiv _ := Equiv.refl _
  bytes_eq _ := rfl

def c2Leaf {n : Nat} (tag : Option Nat) (payload : LeafFamily.Leaf ByteLeaves n) :
    Segment ByteLeaves Unit Nat n :=
  ⟨.leaf none tag n, payload⟩

example {n : Nat} (segment : Segment ByteLeaves Unit Nat n) :
    (segmentSigmaEquiv n segment).2 = segment.payload :=
  segmentSigmaEquiv_roundtrip segment

def c2Segment : Segment ByteLeaves Unit Nat 2 :=
  Segment.fuse none
    (c2Leaf (n := 1) (some 1) ⟨[0x11], by decide⟩)
    (c2Leaf (n := 1) (some 2) ⟨[0x22], by decide⟩)

example : (byteSigmaEquiv 2 byteIdentityIso c2Segment).1 = c2Segment.layout := rfl

example : Segment.bytesPayload (F := ByteLeaves)
      (byteSigmaEquiv 2 byteIdentityIso c2Segment).1
      (byteSigmaEquiv 2 byteIdentityIso c2Segment).2 = c2Segment.bytes :=
  byteSigmaEquiv_bytes byteIdentityIso c2Segment

end Silmaril.TaggedSegments


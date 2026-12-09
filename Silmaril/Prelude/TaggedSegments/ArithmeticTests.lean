module

public import Silmaril.Prelude.TaggedSegments.Arithmetic

@[expose] public section

namespace Silmaril.TaggedSegments

def zeroPacked : PackedNat 0 := ⟨0, by decide⟩

def byte11 : PackedNat 8 := ⟨0x11, by decide⟩

def byte22 : PackedNat 8 := ⟨0x22, by decide⟩

def word2211 : PackedNat 16 := ⟨0x2211, by decide⟩

def emptySegment : PackedSegment Unit Unit 0 :=
  packedLeaf none none zeroPacked

def mixedSegment : PackedSegment Unit Unit 2 :=
  Segment.fuse none
    (packedLeaf (n := 1) none none byte11)
    (packedLeaf (n := 1) none none byte22)

def highBitSegment : PackedSegment Unit Unit 2 :=
  packedLeaf (n := 2) none none word2211

example : (0 + 0 ≤ 0) = true := by decide

example : mixedSegment.packedSliceArithmetic? 0 3 = none := by
  rfl

example : mixedSegment.layout.size = 2 := by rfl
example : highBitSegment.layout.size = 2 := by rfl

end Silmaril.TaggedSegments


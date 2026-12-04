module

public import Silmaril.Prelude.TaggedSegments.AdvancedThms
public import Silmaril.Prelude.TaggedSegments.Bridge.Thms

@[expose] public section

namespace Silmaril.TaggedSegments

def testPacked8 (value : Nat) (bound : value < 256) : PackedNat 8 :=
  ⟨value, bound⟩

def testPacked16 (value : Nat) (bound : value < 65536) : PackedNat 16 :=
  ⟨value, bound⟩

def testPacked0 : PackedNat 0 := ⟨0, by decide⟩

def TestByteLeaves : LeafFamily where
  Leaf n := {bs : List UInt8 // bs.length = n}
  bytes x := x.1
  get x i := x.1[i.1]'(by rw [x.2]; exact i.2)
  length_bytes x := x.2
  get_eq_bytes x i := rfl

def listLeaf {Ann Tag : Type} {n : Nat} (annotation : Option Ann) (tag : Option Tag)
    (payload : LeafFamily.Leaf TestByteLeaves n) : Segment TestByteLeaves Ann Tag n := by
  exact ⟨.leaf annotation tag n, payload⟩

def nestedTest : PackedSegment Unit Nat 2 :=
  Segment.fuse (F := PackedLeaves) none (packedLeaf (n := 0) (some ()) none testPacked0)
    (Segment.fuse (F := PackedLeaves) (some ())
      (packedLeaf (n := 1) none (some 7) (testPacked8 0x11 (by decide)))
      (packedLeaf (n := 1) none (some 8) (testPacked8 0x22 (by decide))))

def flatTest : PackedSegment Unit Nat 2 :=
  packedLeaf (n := 2) (some ()) (some 9) (show PackedNat (8 * 2) from ⟨0x2211, by decide⟩)

def listNested : Segment TestByteLeaves Unit Nat 2 :=
  Segment.fuse (F := TestByteLeaves) none
    (listLeaf (n := 1) (some ()) (some 1) ⟨[0x11], by decide⟩)
    (listLeaf (n := 1) none (some 2) ⟨[0x22], by decide⟩)

def listFlat : Segment TestByteLeaves Unit Nat 2 :=
  listLeaf (n := 2) none (some 3) ⟨[0x11, 0x22], by decide⟩

def lookupSteps : {n : Nat} → (layout : Layout Unit Nat n) → Fin n → Nat
  | _, .empty, index => nomatch index
  | _, .leaf _ _ _, _ => 1
  | _, .node _ (m := m) left right, index =>
      if h : index.1 < m then
        1 + lookupSteps left ⟨index.1, h⟩
      else
        1 + lookupSteps right ⟨index.1 - m, by omega⟩

example : nestedTest.layout.size = 2 := by rfl
example : lookupSteps nestedTest.layout ⟨1, by decide⟩ = 3 := by
  change lookupSteps (.node none (.leaf (some ()) none 0)
      (.node (some ()) (.leaf none (some 7) 1) (.leaf none (some 8) 1)))
      ⟨1, by decide⟩ = 3
  rfl
example : nestedTest.bytes.length = 2 := by exact nestedTest.bytes_length
example : Segment.bytes (F := TestByteLeaves) listNested = [0x11, 0x22] := by
  change [0x11] ++ [0x22] = [0x11, 0x22]
  rfl
example : Segment.bytes (F := TestByteLeaves) listFlat = [0x11, 0x22] := by rfl
example : Segment.ByteEq (F := TestByteLeaves) listNested listFlat := by
  change [0x11, 0x22] = [0x11, 0x22]
  rfl
example : Segment.splitBytes? (F := TestByteLeaves) listNested 1 = some ([0x11], [0x22]) := by
  change (if 1 ≤ 2 then some ([0x11], [0x22]) else none) = _
  simp
example : Segment.sliceBytes? (F := TestByteLeaves) listNested 1 1 = some [0x22] := by
  change (if 1 + 1 ≤ 2 then some [0x22] else none) = _
  simp

end Silmaril.TaggedSegments


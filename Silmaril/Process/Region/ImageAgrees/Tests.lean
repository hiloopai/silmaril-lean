module

public import Silmaril.Process.Region.ImageAgrees.Thms

/-! Executable checks of packed `imageByte` reads: payload across the file/BSS boundary, a
stored BSS zero, adjacent owners, a gap, an overlap, and the different LPS `memoryRead`.

Segment A `[0x10,0x14)` rx is built by the loader's `ELFImage.segment` from a two-byte file
slice and a four-byte memory size, so it holds `1 2` then the BSS zeros `0 0`.
B `[0x14,0x16)` r is adjacent to A; `[0x16,0x18)` is a gap; C `[0x18,0x1a)` and
D `[0x19,0x1b)` overlap at `0x19`. -/

namespace Silmaril.Process.Region.ImageAgreesTests

open Silmaril Silmaril.Machine

/-- PT_LOAD, r-x, file offset 1, at `0x10`, file size 2, memory size 4. -/
def loadPh : Formats.ELF.ProgramHeader := ⟨1, 5, 1, 0x10, 0x10, 2, 4, 0⟩
def loadFile : Formats.ELF.Bytes := #[0xaa, 1, 2, 0xbb]
def segA : LPS.Segment := LPS.ELFImage.segment loadFile loadPh
def segB : LPS.Segment := ⟨0x14, 2, "r", [7, 8]⟩
def segC : LPS.Segment := ⟨0x18, 2, "r", [5, 6]⟩
def segD : LPS.Segment := ⟨0x19, 2, "r", [9, 9]⟩
def demo : LPS.Image := ⟨[segA, segB, segC, segD], 0x10, ⟨0, 0, 0⟩⟩

abbrev m : Machine.Memory := Machine.Memory.ofReader (imageByte demo)

theorem segA_base : segA.base = 0x10 := rfl
theorem segA_size : segA.size = 4 := rfl

-- The loader keeps the exact file slice and appends the zero-filled BSS.
example : segA.bytes = [1, 2, 0, 0] := by decide
-- Payload, little-endian, across A's file/BSS boundary.
example : (m.readPacked? ⟨0x10, 4⟩).map (·.val) = some 0x00000201 := by decide
-- A stored BSS zero reads `some 0`.
example : (m.readPacked? ⟨0x12, 2⟩).map (·.val) = some 0 := by decide
-- Adjacent unique owners A and B join into one read.
example : (m.readPacked? ⟨0x13, 2⟩).map (·.val) = some 0x0700 := by decide
-- A gap gives no read, so no value agrees, not even `0`.
example : m.readPacked? ⟨0x15, 2⟩ = none := by decide
example (v : PackedNat (8 * 1)) : ¬ m.Agrees ⟨0x16, 1⟩ v :=
  not_agrees_of_owners_ne_one (image := demo) (s := ⟨0x16, 1⟩) (i := 0)
    (by decide) (by decide) v
-- An overlap gives no read and no first-owner guess, although both owners store a byte.
example : m.readPacked? ⟨0x19, 1⟩ = none := by decide
example : (m.readPacked? ⟨0x18, 1⟩).map (·.val) = some 5 := by decide
example (v : PackedNat (8 * 1)) : ¬ m.Agrees ⟨0x19, 1⟩ v :=
  not_agrees_of_owners_ne_one (image := demo) (s := ⟨0x19, 1⟩) (i := 0)
    (by decide) (by decide) v

/-! `LPS.memoryRead` is a different observer: on the overlap it returns the first containing
readable segment's byte, and it refuses the span across adjacent A and B that `imageByte`
joins. -/
example : LPS.memoryRead demo.segments 0x19#64 1 = some [6] := by
  simp [LPS.memoryRead, LPS.findSegment, demo, segA_base, segA_size, segB, segC, segD,
    LPS.Segment.readable, LPS.uns, LPS.Segment.byteAt]
example : LPS.memoryRead demo.segments 0x13#64 2 = none := by
  simp [LPS.memoryRead, LPS.findSegment, demo, segA_base, segA_size, segB, segC, segD, LPS.uns]

end Silmaril.Process.Region.ImageAgreesTests

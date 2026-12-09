module

import Silmaril.Prelude.ByteVec.Thms

/-! Boundary and interoperability examples for the native bit and byte foundation. -/

open Silmaril

namespace Silmaril.ByteVec.Tests

/-! Native wrapping and exact checked bounds. -/
example : (ByteVec.ofNatWrap 0 1).toNat = 0 := by decide +kernel
example : (ByteVec.ofNatWrap 1 0x1FF).toNat = 0xFF := by decide +kernel
example : (ByteVec.ofNatLT 0xA0 (by decide : 0xA0 < 2 ^ (1 * 8))).toNat = 0xA0 :=
  ByteVec.ofNatLT_toNat _
example : (ByteVec.castWidth (n := 1) (m := 1) rfl (ByteVec.ofNatWrap 1 0xAB)).toNat = 0xAB := by
  exact ByteVec.castWidth_toNat rfl _
example : ByteVec.ofNat? 1 0xFF |>.isSome := by decide +kernel
example : ByteVec.ofNat? 1 0x100 |>.isNone := by decide +kernel
example : BitVec.ofNat? 0 1 |>.isNone := by decide +kernel
example : (BitVec.ofNatWrap 0 1).toNat = 0 := by decide +kernel

/-! Byte zero is low and nonuniform bytes cross the requested byte boundary. -/
def sample : ByteVec 4 := ByteVec.ofNatWrap 4 0x00A1B2C3
example : ByteVec.getByte sample ⟨0, by decide⟩ = 0xC3 := by decide +kernel
example : ByteVec.getByte sample ⟨1, by decide⟩ = 0xB2 := by decide +kernel
example : ByteVec.getByte sample ⟨2, by decide⟩ = 0xA1 := by decide +kernel
example : ByteVec.getByte sample ⟨3, by decide⟩ = 0x00 := by decide +kernel
example : ByteVec.getByte? sample 4 = none := by decide +kernel
example : ByteVec.getByte sample ⟨1, by decide⟩ =
    sample.toListLE[1]'(by simp [ByteVec.toListLE_length, show (1 : Nat) < 4 by decide]) :=
  ByteVec.getByte_toListLE sample ⟨1, by decide⟩

/-! Checked and proof-taking spans, including empty spans at the high boundary. -/
def middle : Span.Relative := ⟨1, 2⟩
def emptyAtEnd : Span.Relative := ⟨4, 0⟩
example : ByteVec.slice? sample middle |>.isSome := by decide +kernel
example : ByteVec.slice? sample emptyAtEnd |>.isSome := by decide +kernel
example : ByteVec.slice? sample ⟨4, 1⟩ |>.isNone := by decide +kernel
example : (ByteVec.slice sample middle (by decide +kernel)).toListLE = [0xB2, 0xA1] := by
  decide +kernel
example : (ByteVec.slice sample middle (by decide +kernel)).toListLE =
    (sample.toListLE.drop 1).take 2 := ByteVec.slice_toListLE sample middle (by decide +kernel)
example : (ByteVec.slice sample emptyAtEnd (by decide +kernel)).toNat = 0 := by decide +kernel

/-! Little-endian joins put the first operand in low bits and low bytes. -/
example : (BitVec.join (BitVec.ofNatWrap 8 0x34) (BitVec.ofNatWrap 8 0x12)).toNat = 0x1234 := by
  decide +kernel
example : (ByteVec.join (ByteVec.ofNatWrap 2 0x12A0) (ByteVec.ofNatWrap 1 0x34)).toNat =
    0x3412A0 := by decide +kernel
example : (ByteVec.join (ByteVec.ofNatWrap 2 0x12A0) (ByteVec.ofNatWrap 1 0x34)).toNat =
    (ByteVec.ofNatWrap 1 0x34).toNat <<< 16 ||| (ByteVec.ofNatWrap 2 0x12A0).toNat := by
  exact ByteVec.join_toNat _ _
example : (ByteVec.join (ByteVec.ofNatWrap 2 0x12A0) (ByteVec.ofNatWrap 1 0x34)).toListLE =
    [0xA0, 0x12, 0x34] := by
  rw [ByteVec.join_toListLE]
  decide +kernel

/-! Exact list and byte-array boundaries, including zero width and high-end zero bytes. -/
def highEnd : ByteVec 3 := ByteVec.ofListLE [0xA0, 0x12, 0x00] (by decide)
def emptyBytes : ByteVec 0 := ByteVec.ofListLE [] rfl
example : highEnd.toListLE = [0xA0, 0x12, 0x00] := ByteVec.toListLE_ofListLE _ (by decide)
example : ByteVec.ofListLE highEnd.toListLE (ByteVec.toListLE_length highEnd) = highEnd :=
  ByteVec.ofListLE_toListLE highEnd
example : highEnd.toByteArray.data.toList = [0xA0, 0x12, 0x00] := by decide +kernel
example : highEnd.toByteArray.size = 3 := ByteVec.toByteArray_size highEnd
example : emptyBytes.toListLE = [] := by decide +kernel
example : emptyBytes.toByteArray.size = 0 := ByteVec.toByteArray_size emptyBytes
example : ByteVec.ofByteArray? 0 emptyBytes.toByteArray |>.isSome := by decide +kernel
example : ByteVec.ofListLE? 0 [] = some emptyBytes := by decide +kernel
example : ByteVec.ofListLE? 3 [0xA0, 0x12, 0x00] |>.isSome := by decide +kernel
example : ByteVec.ofListLE? 2 [0xA0, 0x12, 0x00] |>.isNone := by decide +kernel
example : ByteVec.ofByteArray? 3 highEnd.toByteArray |>.isSome := by decide +kernel
example : (ByteVec.ofByteArray 3 highEnd.toByteArray (by decide)).toByteArray = highEnd.toByteArray :=
  ByteVec.ofByteArray_toByteArray _ _
example : ByteVec.ofByteArray 3 highEnd.toByteArray (by decide) = highEnd :=
  ByteVec.ofByteArray_toByteArray_of_vec highEnd
example : ByteVec.ofByteArray? 3 highEnd.toByteArray = some highEnd := by decide +kernel

/-! Byte-to-bit conversion checks divisibility and records the exact aligned width. -/
def alignedBits : BitVec 16 := BitVec.ofNatWrap 16 0x1234
def alignedPacked : PackedBytes := ⟨2, ByteVec.ofNatWrap 2 0x1234⟩
example : PackedBytes.ofBits? alignedBits |>.isSome := by decide +kernel
example : PackedBytes.ofBits? (BitVec.ofNatWrap 7 0x7F) |>.isNone := by decide +kernel
example : (PackedBytes.toBits alignedPacked).toNat = 0x1234 := by decide +kernel
example : ∃ hw : 16 = alignedPacked.1 * 8,
    BitVec.cast hw alignedBits = alignedPacked.toBits ∧ alignedPacked.toBits.toNat = alignedBits.toNat := by
  apply ByteVec.ofBits?_spec alignedBits
  decide +kernel

end Silmaril.ByteVec.Tests

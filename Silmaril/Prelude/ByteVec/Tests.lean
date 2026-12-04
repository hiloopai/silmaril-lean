module

import Silmaril.Prelude.ByteVec.Thms

/-! Boundary and interoperability examples for the native bit and byte foundation. -/

open Silmaril

namespace Silmaril.ByteVec.Tests

/-! Native wrapping and exact checked bounds. -/
example : (ByteVec.ofNatWrap 0 1).toNat = 0 := by decide +kernel
example : (ByteVec.ofNatWrap 1 0x1FF).toNat = 0xFF := by decide +kernel
example : (ByteVec.castWidth (n := 1) (m := 1) rfl (ByteVec.ofNatWrap 1 0xAB)).toNat = 0xAB := by
  exact ByteVec.castWidth_toNat rfl _
example : ByteVec.ofNat? 1 0xFF |>.isSome := by decide +kernel
example : ByteVec.ofNat? 1 0x100 |>.isNone := by decide +kernel
example : BitVec.ofNat? 0 1 |>.isNone := by decide +kernel
example : (BitVec.ofNatWrap 0 1).toNat = 0 := by decide +kernel

/-! Byte zero is low and nonuniform bytes cross the requested byte boundary. -/
def sample : ByteVec 3 := ByteVec.ofNatWrap 3 0xA1B2C3
example : ByteVec.getByte sample ⟨0, by decide⟩ = 0xC3 := by decide +kernel
example : ByteVec.getByte sample ⟨1, by decide⟩ = 0xB2 := by decide +kernel
example : ByteVec.getByte sample ⟨2, by decide⟩ = 0xA1 := by decide +kernel
example : ByteVec.getByte? sample 3 = none := by decide +kernel

/-! Checked and proof-taking spans, including empty spans at the high boundary. -/
def middle : Span.Relative := ⟨1, 1⟩
def emptyAtEnd : Span.Relative := ⟨3, 0⟩
example : ByteVec.slice? sample middle |>.isSome := by decide +kernel
example : ByteVec.slice? sample emptyAtEnd |>.isSome := by decide +kernel
example : ByteVec.slice? sample ⟨3, 1⟩ |>.isNone := by decide +kernel
example : (ByteVec.slice sample middle (by decide +kernel)).toNat = 0xB2 := by decide +kernel
example : (ByteVec.slice sample emptyAtEnd (by decide +kernel)).toNat = 0 := by decide +kernel

/-! Little-endian join puts its first operand in low bits. -/
example : (BitVec.join (BitVec.ofNatWrap 8 0x34) (BitVec.ofNatWrap 8 0x12)).toNat = 0x1234 := by
  decide +kernel

/-! Exact list and byte-array boundaries, including leading zero bytes. -/
def leading : ByteVec 3 :=
  ByteVec.ofListLE [0x00, 0x12, 0xA0] (by decide) (by decide)
example : leading.toListLE = [0x00, 0x12, 0xA0] := ByteVec.toListLE_ofListLE _ (by decide) (by decide)
example : leading.toByteArray.data.toList = [0x00, 0x12, 0xA0] := by decide +kernel
example : leading.toByteArray.size = 3 := ByteVec.toByteArray_size leading
example : ByteVec.ofListLE? 3 [0x00, 0x12, 0xA0] |>.isSome := by decide +kernel
example : ByteVec.ofListLE? 2 [0x00, 0x12, 0xA0] |>.isNone := by decide +kernel
example : ByteVec.ofByteArray? 3 leading.toByteArray |>.isSome := by decide +kernel

/-! Byte-to-bit conversion checks divisibility instead of silently truncating. -/
example : PackedBytes.ofBits? (BitVec.ofNatWrap 16 0x1234) |>.isSome := by decide +kernel
example : PackedBytes.ofBits? (BitVec.ofNatWrap 7 0x7F) |>.isNone := by decide +kernel
example : (PackedBytes.toBits ⟨2, ByteVec.ofNatWrap 2 0x1234⟩).toNat = 0x1234 := by
  decide +kernel

end Silmaril.ByteVec.Tests

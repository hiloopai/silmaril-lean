module

import Silmaril.Prelude.Stream.Operations.Alignment.Thms
import Silmaril.Prelude.Stream.Operations.Packed.Thms
import Silmaril.Prelude.Stream.Operations.Quotient.Thms

/-! Kernel-checked examples of the finite operation policy and packed boundaries. -/

namespace Silmaril.Streams

private def bytes := Indexed.ofList ([0x11, 0x22, 0x33, 0x44] : List UInt8)

-- A self-copy still sees the original source after the first overwritten position.
example : (bytes.memcpy 1 bytes 0 10).toList = [0x11, 0x11, 0x22, 0x33] := by decide

-- Both source and destination clip. A zero byte at EOF remains part of the prefix.
example : (bytes.memcpy 3 (Indexed.ofList [0]) 0 99).toList = [0x11, 0x22, 0x33, 0] :=
  by decide

example : (bytes.memset 0 0 0).toList = bytes.toList := by decide
example : (bytes.memset 9 99 0).toList = bytes.toList := by decide
example : (bytes.slice 9 99).toList = [] := by decide
example : bytes.get? 4 = none ∧ bytes.getD 4 = 0 := by decide

example : bytes.memchr 1 30 0x22 = some 1 := by decide
example : bytes.memchr 4 30 0 = none := by decide
example : bytes.memchr 0 0 0x11 = none := by decide
example : bytes.memcmp 3 bytes 0 0 = .eq := by decide
example : bytes.memcmp 4 (Indexed.ofList [0]) 0 1 = .lt := by decide
example : ListOps.memcmp ([0x80] : List UInt8) 0 [0x7f] 0 1 = .gt := by decide

private def bits := Indexed.ofList [true, true, false, false, false]

example : (bits.memcpy 1 bits 0 3).toList = [true, true, true, false, false] := by decide
example : (bits.memset 3 10 true).toList = [true, true, false, true, true] := by decide
example : bits.memchr 3 10 false = some 3 := by decide
example : bits.memcmp 2 (Indexed.ofList [false]) 0 3 = .gt := by decide

-- Only the in-range values determine quotient equality.
example :
    Observed.ofIndexed (⟨1, fun i => i == 0⟩ : Indexed Bool) =
      Observed.ofIndexed (⟨1, fun _ => true⟩ : Indexed Bool) := Observed.eq_of_toList_eq rfl

example : ((Observed.ofList [true, false]).drop 1).toList = [false] := by decide
example : splitLeftLength 0 = 0 ∧ splitLeftLength 1 = 1 := by decide
example : (bits.split.1.length, bits.split.2.length) = (4, 1) := by decide
example : (bytes.split.1.length, bytes.split.2.length) = (2, 2) := by decide

private def words : KBits :=
  KBits.ofList [true, false, true] ++ KBits.ofList [false, true, true]

-- The window crosses a non-octet boundary and preserves its exact three-bit length.
example : (words.readClipped 2 3).bitLen = 3 := rfl
example : (words.readClipped 2 3).bytes = KBytes.leaf 1 0xA0 := rfl
example : (words.readClipped 2 3).toKBits.toList = [true, false, true] := by decide
example : (words.readClipped 10 0).bytes = KBytes.leaf 0 0 := rfl

private def words64 : KBits :=
  .leaf 64 (Nat.shiftLeft 0xAB 56) ++ .leaf 64 0x12

example : (words64.readClipped 60 8).bytes = KBytes.leaf 1 0xB1 := rfl

private def pages : KBytes :=
  .leaf 4096 (Nat.shiftLeft 0xAB (8 * 4095)) ++ .leaf 4096 0x3412

-- The first byte in the window occupies the low bits of the packed result.
example : pages.readClipped 4095 3 = KBytes.leaf 3 0x3412AB := rfl

-- Four bits from each page, MSB first inside the resulting octet.
set_option exponentiation.threshold 32768 in
example :
    ((KBits.ofKBytes pages).readClipped (8 * 4096 - 4) 8).bytes = KBytes.leaf 1 0xB1 := rfl

private def finiteBits := FiniteValid.ofList [true, false, false, true, false]

example :
    (finiteBits.slice 2 6).toList = [false, true, false] ∧
      (finiteBits.slice 2 6).bitLength = 3 ∧
      (finiteBits.slice 2 6).bits.get 3 = false := by decide

private def finiteBytes := ByteAligned.ofBytes [0x80, 0x7f, 0]

example : (finiteBytes.split.1.byteLength, finiteBytes.split.2.byteLength) = (2, 1) := by decide

example : finiteBytes.val.memcmp 0 finiteBytes.val 8 8 = .gt := by
  have h := ByteAligned.memcmp_bits finiteBytes finiteBytes 0 1 1
  change finiteBytes.val.memcmp 0 finiteBytes.val 8 8 = finiteBytes.memcmp 0 finiteBytes 1 1 at h
  exact h.trans (by decide)

-- A high bit in the raw tail stays outside the concatenated bit prefix.
private def bitPrefix : FiniteView.Prefix StreamRepresentation.bit :=
  Quotient.mk _ (FiniteView.ofRaw StreamRepresentation.bit ⟨⟨fun i => i == 0 || i == 4⟩, 2⟩)

example : (bitPrefix.cat bitPrefix).toObserved.toList = [true, false, true, false] := by decide

private def bytePrefix : ByteAlignedView.Prefix :=
  Quotient.mk _ (ByteAlignedView.ofBytes [0x80, 0x7f, 0])

example : (bytePrefix.memcpy 1 bytePrefix 0 7).toObserved.toList = [0x80, 0x80, 0x7f] := by
  decide

example : (bytePrefix.slice 2 7).toObserved.toList = [0] := by decide

end Silmaril.Streams

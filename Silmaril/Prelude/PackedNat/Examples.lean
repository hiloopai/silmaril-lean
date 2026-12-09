module

import Silmaril.Prelude.PackedNat.Words.Thms
import Silmaril.Prelude.PackedNat.Sector.Thms
import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Prelude.PackedNat.Named.Thms

/-! # Fixed-width bounded naturals: kernel-checked examples

Every concrete example is checked by the kernel (`decide +kernel`). The wide test values are
`2 ^ n / 3` (alternating bits) and `2 ^ n / 7` (period-3 bits), dense across the whole width.
The symbolic examples hold for every input. -/

set_option exponentiation.threshold 32768

namespace Silmaril.PackedNat.Examples

open Silmaril.PackedNat

/-! ## The shift form and the division form -/

/-- Byte 3 by a shift of 24 is the division by `256 ^ 3`, for every `v`. -/
example (v : Nat) : slice v 24 8 = v / 256 ^ 3 % 256 := slice_byte v 3

example (v : Nat) : (byte v 3).toNat = v / 256 ^ 3 % 256 := toNat_byte v 3

/-- The xor update is the arithmetic splice, for every input. -/
example (v y : Nat) :
    setSlice v 40 24 y = v % 2 ^ 40 + 2 ^ 40 * (y % 2 ^ 24 + 2 ^ 24 * (v / 2 ^ 64)) :=
  setSlice_eq v 40 24 y

-- The same facts on a concrete 8192-bit value, computed by the kernel both ways.
example : slice (2 ^ 8192 / 7) 4099 61 = 2 ^ 8192 / 7 / 2 ^ 4099 % 2 ^ 61 ∧
    setSlice (2 ^ 8192 / 7) 4099 61 12345 =
      2 ^ 8192 / 7 % 2 ^ 4099 + 2 ^ 4099 * (12345 + 2 ^ 61 * (2 ^ 8192 / 7 / 2 ^ 4160)) := by
  decide +kernel

/-! ## Constructors at the boundary -/

example : (ofNat? (2 ^ 8192 - 1) : Option Packed8192).isSome ∧
    (ofNat? (2 ^ 8192) : Option Packed8192) = none ∧
    (ofNatWrap (2 ^ 8192 + 7) : Packed8192) = ofNatWrap 7 ∧
    (ofNatWrap (2 ^ 128 + 5) : Packed128).val = 5 := by
  decide +kernel

/-! ## Bytes, lanes and updates -/

/-- A dense 32768-bit value (a storage page). -/
private def page : Packed32768 := ofNatWrap (2 ^ 32768 / 3)

example : page.getByte 0 = 0x55 ∧ page.getByte 4095 = 0x55 ∧ page.getByte 4096 = 0 ∧
    (page.setByte 4000 0xAB).getByte 4000 = 0xAB ∧
    (page.setByte 4000 0xAB).getByte 3999 = 0x55 ∧
    (page.setLane 64 511 0x0123456789ABCDEF).getLane 64 511 = ofNatWrap 0x0123456789ABCDEF ∧
    (page.getLane 8192 3).val = 2 ^ 8192 / 3 := by
  decide +kernel

/-! ## Zero, exclusive or, and bytes -/

example : (0 : Packed128).val = 0 ∧ (0 : Packed8192).getByte 1000 = 0 ∧
    (page ^^^ page) = 0 ∧ (page ^^^ 0) = page ∧
    (page ^^^ ofNatWrap 0xFF).getByte 0 = 0x55 ^^^ 0xFF := by
  decide +kernel

/-- Short lists are zero-padded at the high end, long ones are rejected by the checked
constructor, and only the wrapping constructor truncates. -/
example : (ofListLE? [1, 2, 3] : Option (PackedNat 32)) = some (ofNatWrap 0x030201) ∧
    (ofListLE? [1, 2, 3] : Option (PackedNat 32)).map toListLE = some [1, 2, 3, 0] ∧
    (ofListLE? [1, 2, 3, 4, 5] : Option (PackedNat 32)) = none ∧
    (ofListLEWrap [1, 2, 3, 4, 5] : PackedNat 32) = ofNatWrap 0x04030201 ∧
    (ofListLE? (ofNatWrap 0x0123456789ABCDEF : PackedNat 64).toListLE : Option (PackedNat 64)) =
      some (ofNatWrap 0x0123456789ABCDEF) := by
  decide +kernel

/-! ## Split and join -/

private def seven : Packed8192 := ofNatWrap (2 ^ 8192 / 7)

example : join (split 4096 4096 seven).1 (split 4096 4096 seven).2 = seven ∧
    split 4096 4096 (join (split 4096 4096 seven).1 (split 4096 4096 seven).2) =
      split 4096 4096 seven ∧
    ((split 4096 4096 seven).2.val = 2 ^ 8192 / 7 / 2 ^ 4096) := by
  decide +kernel

/-! ## Zero at every width, maximum values and byte-count boundaries -/

example : (0 : PackedNat 0).val = 0 ∧ (0 : PackedNat 1).val = 0 ∧ (0 : PackedNat 7).val = 0 ∧
    (0 : Packed4096) = zero ∧ (0 : PackedNat 0).toListLE = [] ∧
    (0 : PackedNat 24).toListLE = [0, 0, 0] ∧
    (0 : Packed1024).toListLE = List.replicate 128 0 := by
  decide +kernel

example (x : PackedNat 0) : x = 0 := eq_zero_of_width_zero x

-- The maximum value: every byte `0xFF`, `~~~0`, and one more wraps to `0`.
example : (ofNatWrap (2 ^ 64 - 1) : PackedNat 64).toListLE = List.replicate 8 0xFF ∧
    (~~~(0 : PackedNat 64)) = ofNatWrap (2 ^ 64 - 1) ∧
    (ofNatWrap (2 ^ 64 - 1 + 1) : PackedNat 64) = 0 ∧
    (ofNat? (2 ^ 64 - 1) : Option (PackedNat 64)).isSome ∧
    (ofNat? (2 ^ 64) : Option (PackedNat 64)) = none := by
  decide +kernel

-- Byte counts at the boundary: `bits / 8` bytes are exact, one more is rejected (and only the
-- wrap truncates), fewer are zero-padded at the high end, and width `0` takes only `[]`.
example : (ofListLE? [1, 2, 3, 4, 5, 6, 7, 8] : Option (PackedNat 64)).map toListLE =
      some [1, 2, 3, 4, 5, 6, 7, 8] ∧
    (ofListLE? [1, 2, 3, 4, 5, 6, 7, 8, 9] : Option (PackedNat 64)) = none ∧
    (ofListLEWrap [1, 2, 3, 4, 5, 6, 7, 8, 9] : PackedNat 64) = ofNatWrap 0x0807060504030201 ∧
    (ofListLE? [] : Option (PackedNat 64)).map toListLE = some (List.replicate 8 0) ∧
    (ofListLE? [0xFF] : Option (PackedNat 64)).map toListLE = some [0xFF, 0, 0, 0, 0, 0, 0, 0] ∧
    (ofListLE? [] : Option (PackedNat 0)) = some 0 ∧
    (ofListLE? [0] : Option (PackedNat 0)) = none := by
  decide +kernel

/-! ## Asymmetric halves, byte concatenation and exclusive or -/

-- A 3-bit low part and a 5-bit high part make one byte; a 1000/7192 split of 8192 bits.
example : (join (ofNatWrap 0b101 : PackedNat 3) (ofNatWrap 0b11001 : PackedNat 5)).val =
      0b11001101 ∧
    (join (split 1000 7192 seven).1 (split 1000 7192 seven).2 : PackedNat (1000 + 7192)).val =
      seven.val ∧
    (split 1000 7192 seven).1.val = seven.val % 2 ^ 1000 := by
  decide +kernel

-- Bytes of a join are the bytes of its parts, low part first (byte-aligned widths).
example : (join (ofNatWrap 0x0201 : PackedNat 16) (ofNatWrap 0x050403 : PackedNat 24)).toListLE =
    [1, 2, 3, 4, 5] := by
  decide +kernel

example (a : PackedNat 16) (b : PackedNat 24) :
    (join a b).toListLE = a.toListLE ++ b.toListLE :=
  toListLE_join a b (by decide) (by decide)

-- Exclusive or: bytewise, and through join and split.
example : (ofNatWrap 0x0F0F : PackedNat 16) ^^^ ofNatWrap 0x00FF = ofNatWrap 0x0FF0 ∧
    ((ofNatWrap 0x0F0F : PackedNat 16) ^^^ ofNatWrap 0x00FF).toListLE = [0xF0, 0x0F] ∧
    join (ofNatWrap 1 : PackedNat 8) (ofNatWrap 2 : PackedNat 8) ^^^
        join (ofNatWrap 3 : PackedNat 8) (ofNatWrap 4 : PackedNat 8) =
      join (ofNatWrap (1 ^^^ 3) : PackedNat 8) (ofNatWrap (2 ^^^ 4)) := by
  decide +kernel

example (x y : Packed8192) : x ^^^ y ^^^ y = x := by simp

/-! ## One 1024-byte number as two sectors -/

example : (seven.toSectors.2).val = seven.val >>> 4096 ∧
    (seven.toSectors.1).val = seven.val % 2 ^ 4096 ∧
    Packed8192.ofSectors seven.toSectors.1 seven.toSectors.2 = seven ∧
    (Packed8192.ofSectors (Sector.ofNatWrap 1) (Sector.ofNatWrap 2)).getByte 0 = 1 ∧
    (Packed8192.ofSectors (Sector.ofNatWrap 1) (Sector.ofNatWrap 2)).getByte 512 = 2 ∧
    (0 : Packed8192).toSectors = (Sector.zero, Sector.zero) := by
  decide +kernel

/-! ## The named API -/

-- Halves are concrete shifts and masks, at the named types.
example : seven.lowHalf.val = seven.val % 2 ^ 4096 ∧ seven.highHalf.val = seven.val >>> 4096 ∧
    Packed8192.ofHalves seven.lowHalf seven.highHalf = seven ∧
    (Packed8192.ofHalves (ofNatWrap 1) (ofNatWrap 2)).getByte 512 = 2 ∧
    (Packed256.ofHalves (ofNatWrap 0xAB) 0).toListLE.take 2 = [0xAB, 0] ∧
    Packed128.highHalf ((Packed128.ofHalves (ofNatWrap 1) (ofNatWrap 2)).setByte 8 7) =
      ofNatWrap 7 := by
  decide +kernel

example (lo hi : Packed4096) : (Packed8192.ofHalves lo hi).highHalf = hi := by simp

example (x : Packed32768) : x.toListLE.length = 4096 := Packed32768.length_toListLE x

/-! ## Bridges -/

example : (Sector.ofNatWrap 0x0102).toPacked.getByte 1 = 1 ∧
    Blake3Page.ofPacked (ofNatWrap (2 ^ 8192 / 3)) = Blake3Page.ofNatWrap (2 ^ 8192 / 3) := by
  decide +kernel

/-! ## The small-width ladder

A 128-bit value reassembled from asymmetric lanes of 64, 32, 16, 8 and 8 bits, and a byte from
lanes of 4, 2, 1 and 1 bits. -/

/-- `0x0F1E2D3C4B5A69788796A5B4C3D2E1F0` from its lanes, lowest first. -/
example : (join (ofUInt64 0x8796A5B4C3D2E1F0) (join (ofUInt32 0x4B5A6978)
      (join (ofUInt16 0x2D3C) (join (ofUInt8 0x1E) (ofUInt8 0x0F)))) : Packed128).val =
    0x0F1E2D3C4B5A69788796A5B4C3D2E1F0 := by
  decide +kernel

example : Packed128.ofU64s 0x8796A5B4C3D2E1F0 0x0F1E2D3C4B5A6978 =
      (join (ofUInt64 0x8796A5B4C3D2E1F0) (join (ofUInt32 0x4B5A6978)
        (join (ofUInt16 0x2D3C) (join (ofUInt8 0x1E) (ofUInt8 0x0F)))) : Packed128) ∧
    (Packed128.ofU64s 0x8796A5B4C3D2E1F0 0x0F1E2D3C4B5A6978).toU64s.2 = 0x0F1E2D3C4B5A6978 := by
  decide +kernel

/-- `0b1011_0110` from a nibble `0110`, two bits `11`, then the bits `0` and `1`. -/
example : toUInt8 (join (ofNatWrap 0b0110 : PackedNat 4)
      (join (ofNatWrap 0b11 : PackedNat 2) (join (ofBool false) (ofBool true)))) = 0b10110110 := by
  decide +kernel

example : splitU64 0x0123456789ABCDEF = (0x89ABCDEF, 0x01234567) ∧
    splitU32 0x89ABCDEF = (0xCDEF, 0x89AB) ∧ splitU16 0xCDEF = (0xEF, 0xCD) ∧
    joinU4 (splitU8 0xEF).1 (splitU8 0xEF).2 = 0xEF ∧
    splitU2 (ofNatWrap 0b10) = (false, true) := by
  decide +kernel

end Silmaril.PackedNat.Examples

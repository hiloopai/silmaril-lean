module

import Silmaril.Prelude.PackedNat.Words.Thms
import Silmaril.Prelude.PackedNat.Sector.Thms
import Silmaril.Prelude.PackedNat.Bytes.Thms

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

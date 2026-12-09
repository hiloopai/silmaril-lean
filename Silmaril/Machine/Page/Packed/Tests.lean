module

import Silmaril.Machine.Page.Packed.Thms

/-! # Compressed pages as packed numbers: kernel-checked examples -/

set_option exponentiation.threshold 32768

namespace Silmaril.Machine.Page.Packed.Tests

open Silmaril Silmaril.Machine.Page

-- Branch order: the left half is the low byte.
example : (Page.branch (.uniform 1) (.uniform 2) : Page 1).toPacked =
      PackedNat.ofNatWrap 0x0201 ∧
    (Page.ofPacked 1 (PackedNat.ofNatWrap 0x0201)).read 0 = 1 ∧
    (Page.ofPacked 1 (PackedNat.ofNatWrap 0x0201)).read 1 = 2 := by
  decide +kernel

-- A uniform page, a sparse update on a 4 KiB page, and the zero page.
example : (Page.uniform 0xAB : Page 4).toPacked =
      PackedNat.ofNatWrap 0xABABABABABABABABABABABABABABABAB ∧
    ((Page.zero : Page4K).update 3000 7).toPacked.getByte 3000 = 7 ∧
    ((Page.zero : Page4K).update 3000 7).toPacked.val = 7 * 256 ^ 3000 ∧
    (Page.ofPacked 12 (0 : Packed32768)).nodeCount = 1 := by
  decide +kernel

-- `ofPacked` normalises: a value with equal halves becomes one `uniform` node.
example : (Page.ofPacked 3 (PackedNat.ofNatWrap 0x0505050505050505)).nodeCount = 1 := by
  decide +kernel

-- Exclusive or on both sides.
example : (Page.xor ((Page.zero : Page 4).update 5 0xF0) (.uniform 0x0F)).toPacked =
    ((Page.zero : Page 4).update 5 0xF0).toPacked ^^^ (Page.uniform 0x0F : Page 4).toPacked := by
  decide +kernel

-- Named types: orientation (left = low half), update = setByte, zero padding from bytes.
example : (Page.compose (.uniform 1) (.uniform 2) : Page 4).toPacked =
      Packed128.ofHalves (PackedLog.uniform 3 1) (PackedLog.uniform 3 2) ∧
    Packed128.lowHalf (Page.compose (.uniform 1) (.uniform 2) : Page 4).toPacked =
      PackedLog.uniform 3 1 ∧
    ((Page.zero : Page4K).update 3000 7).toPacked = (0 : Packed32768).setByte 3000 7 ∧
    (Page.ofPacked 4 (PackedNat.ofListLEWrap [1, 2, 3])).read 2 = 3 ∧
    (Page.ofPacked 4 (PackedNat.ofListLEWrap [1, 2, 3])).read 3 = 0 ∧
    ((Page.zero : Page1K).update 700 9).toPacked.toListLE.length = 1024 := by
  decide +kernel

end Silmaril.Machine.Page.Packed.Tests

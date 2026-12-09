module

import Silmaril.Prelude.CacheLine.Thms

/-! Kernel-checked examples for `CacheLine` (`decide +kernel`). -/

namespace Silmaril.CacheLine.Tests

open Silmaril

set_option exponentiation.threshold 512

/-- The bytes `0, 1, …, 63` in order. -/
def ramp : List UInt8 := (List.range 64).map UInt8.ofNat

/-- The checked byte constructor accepts 64 bytes and gives them back. -/
example : ((CacheLine.ofListLE? ramp).map CacheLine.toListLE) = some ramp := by decide +kernel

/-- Byte `i` is the little-endian digit: byte `5` of the ramp is `5`. -/
example : ((CacheLine.ofListLE? ramp).map (CacheLine.getByte · 5)) = some 5 := by decide +kernel

/-- Other lengths are rejected. -/
example : CacheLine.ofListLE? (ramp.take 63) = none := by decide +kernel

/-- Packing two halves: the low half's 32 bytes come first. -/
example : (CacheLine.ofHalves 0x0201#256 0x03#256).toListLE.take 3 = [1, 2, 0] ∧
    (CacheLine.ofHalves 0x0201#256 0x03#256).toListLE[32]! = 3 := by decide +kernel

/-- Splitting is the inverse of packing. -/
example : (CacheLine.ofHalves 0xabc#256 0xdef#256).halves = (0xabc#256, 0xdef#256) := by decide +kernel

end Silmaril.CacheLine.Tests

namespace Silmaril.CacheLine.Tests

open Silmaril

set_option exponentiation.threshold 512

/-- Byte lane `0` is `0xFF`, lane `1` is `0`. -/
def a : CacheLine := CacheLine.ofNatWrap 0xFF
def b : CacheLine := CacheLine.ofNatWrap 0x01

/-- **Whole-value addition carries across lanes**: `0xFF + 0x01 = 0x100`, so byte lane `1`
becomes `1`. -/
example : (a + b).val = 0x100 := by decide +kernel

/-- **Lane-wise addition does not**: byte lane `0` wraps to `0`, lane `1` stays `0`. -/
example : (CacheLine.laneAdd CacheLine.LaneWidth.b8 a b).val = 0 := by decide +kernel

/-- The same at 64-bit lanes: no carry out of lane `0` into lane `1`. -/
example : (CacheLine.laneAdd CacheLine.LaneWidth.b64 (CacheLine.ofNatWrap (2 ^ 64 - 1)) b).val = 0 ∧
    (CacheLine.ofNatWrap (2 ^ 64 - 1) + b).val = 2 ^ 64 := by decide +kernel

/-- Lane update and extraction at 32 bits. -/
example : (CacheLine.getLane CacheLine.LaneWidth.b32
    (CacheLine.setLane CacheLine.LaneWidth.b32 CacheLine.zero ⟨5, by decide⟩ 0xdeadbeef#32) ⟨5, by decide⟩).toNat =
    0xdeadbeef ∧
    (CacheLine.setLane CacheLine.LaneWidth.b32 CacheLine.zero ⟨5, by decide⟩ 0xdeadbeef#32).val =
      0xdeadbeef * 2 ^ 160 := by decide +kernel

/-- Wrapping at the top: `0 - 1` is all ones; shifting left drops the high bits. -/
example : (CacheLine.zero - b).val = 2 ^ 512 - 1 ∧ ((CacheLine.ofNatWrap (2 ^ 511)) <<< 1).val = 0 := by
  decide +kernel

end Silmaril.CacheLine.Tests

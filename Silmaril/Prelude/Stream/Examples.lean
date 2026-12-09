module

import Silmaril.Prelude.Stream.Thms
import Silmaril.Prelude.Bits.Defs

/-! # Kernel checks for infinite stream observations -/

namespace Silmaril.Streams

private def octets : ByteStream := ⟨fun i => if i = 0 then 0x81 else if i = 1 then 0x40 else 0xA5⟩

-- The next octet starts at logical bit eight. Bits are high-first within both octets.
example : octets.toBits.get 6 = false ∧ octets.toBits.get 7 = true ∧
    octets.toBits.get 8 = false ∧ octets.toBits.get 9 = true := by decide +kernel

-- An unaligned bit interval crosses the octet boundary, with no padding in its value.
example : octets.toBits.toBitRanges.get 7 4 = 0xA := by decide +kernel

-- The same two octets as one MSB-first word and as a little-endian numeric byte range.
example : octets.toBits.toBitRanges.get 0 16 = 0x8140 ∧
    octets.toBits.toByteRanges.get 0 2 = (KBytes.leaf 2 0x4081).read 0 2 ∧
    octets.toBits.toByteRanges.get 1 2 = 0xA540 := by decide +kernel

-- Width three straddles octets. Block 2 is 0b010 and block 3 is 0b100.
example : (octets.equivBitVecs 3 (by decide)).get 2 = 2#3 ∧
    octets.toBits.toAlignedRanges.get 3 2 2 = 0x22 := by decide +kernel

-- The existing packed KBits convention agrees at logical bit indices across the seam.
example : octets.toBits.get 7 = KBits.Packed.pbit 0x4081 7 ∧
    octets.toBits.get 8 = KBits.Packed.pbit 0x4081 8 ∧
    octets.toBits.get 9 = KBits.Packed.pbit 0x4081 9 := by decide +kernel

-- Native words have their Lean widths, and larger generic words have no native-width limit.
example : ((⟨fun _ => 0x8001⟩ : UInt16Stream).toBitVecs.get 0).toNat = 0x8001 ∧
    ((⟨fun _ => 0x80000001⟩ : UInt32Stream).toBitVecs.get 0).toNat = 0x80000001 ∧
    ((⟨fun _ => 0x8000000000000001⟩ : UInt64Stream).toBitVecs.get 0).toNat = 0x8000000000000001 := by
  decide +kernel

private def wide : BitVecStream 130 := ⟨fun i => if i = 1 then BitVec.ofNat 130 (2 ^ 129) else 1⟩

example : wide.toBits.get 128 = false ∧ wide.toBits.get 129 = true ∧
    wide.toBits.get 130 = true ∧ wide.toBits.get 131 = false := by decide +kernel

-- An empty interval and a zero-width word each refine to the sole value of their width.
example : octets.toBits.toNatBlocks.get 0 9 = 0 ∧
    octets.toBits.toBitRanges.get 42 0 = 0 ∧
    octets.toBits.toAlignedRanges.get 0 3 10 = 0 ∧
    octets.toBits.toAlignedRanges.get 3 10 0 = 0 ∧
    octets.toBits.toByteRanges.get 4 0 = 0 ∧
    (octets.toBits.toBitVecs 0).toBits.get 12 = false := by decide +kernel

private def inconsistent : BitRangeStream := ⟨fun _ count => if count = 2 then 1 else 0⟩

-- All values fit, but the two-bit read and its singleton observations disagree.
example : inconsistent.Bounded := by
  intro start count
  by_cases h : count = 2
  · subst count
    change 1 < 4
    decide +kernel
  · simpa [inconsistent, h] using Nat.two_pow_pos count

example : ¬ inconsistent.Coherent := by
  intro h
  have he := h 0 2 1 (by decide)
  have hn : (inconsistent.get 0 2).testBit (2 - 1 - 1) ≠ inconsistent.toBits.get (0 + 1) := by
    decide +kernel
  exact hn he

end Silmaril.Streams

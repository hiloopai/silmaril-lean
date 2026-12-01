module

import Silmaril.Prelude.Words.Pack.Thms

/-! # Packed word sequences: kernel-reduction examples

All examples use `decide +kernel` (certified kernel evaluation).

## Two UInt64 per 128-bit chunk: the genuine multiword case

`KWord64Packed` packs 2 × UInt64 words into a single `Fin (2 ^ 128)` chunk.
Each chunk is a two-limb GMP integer in the kernel.

### Nat bit-cost of kernel evaluation
For a sequence of 4 UInt64 words (2 chunks of `Fin (2^128)`):
- Each `get` requires `chunk.val >>> (i*64) % 2^64` on a 128-bit Nat.
- GMP computes this in O(1) limb operations (2 limbs).
- `decide +kernel` on these small examples is tractable.
- For > 32 words, prefer the `KTokens UInt64` reference representation.
-/

namespace Silmaril.Words.Pack.Tests

open Silmaril.Words.Pack

/-! ## Single-chunk examples: 2 UInt64 words in one 128-bit chunk -/

-- Build a pair
private def pair1 : KWord64Packed := kword64PackedPair 0xDEADBEEF_CAFEBABE 0x0102030405060708

-- size is 2
example : pair1.size = 2 := by decide +kernel

-- lastFill is 2 (fully packed)
example : pair1.lastFill = 2 := by decide +kernel

-- numChunks is 1 (one 128-bit chunk)
example : pair1.chunks.length = 1 := by decide +kernel

-- get word 0 (lower 64 bits of the chunk)
example : (pair1.get 0).val = 0xDEADBEEF_CAFEBABE := by decide +kernel

-- get word 1 (upper 64 bits of the chunk)
example : (pair1.get 1).val = 0x0102030405060708 := by decide +kernel

-- out of bounds returns 0
example : (pair1.get 2).val = 0 := by decide +kernel

/-! ## Two-chunk examples: 4 UInt64 words in two 128-bit chunks -/

-- Build a quad
private def quad1 : KWord64Packed :=
  kword64PackedQuad 0x0000000000000001 0x0000000000000002
                    0x0000000000000003 0x0000000000000004

-- size is 4
example : quad1.size = 4 := by decide +kernel

-- numChunks is 2 (two 128-bit chunks)
example : quad1.chunks.length = 2 := by decide +kernel

-- each word is accessible by index
example : (quad1.get 0).val = 1 := by decide +kernel
example : (quad1.get 1).val = 2 := by decide +kernel
example : (quad1.get 2).val = 3 := by decide +kernel
example : (quad1.get 3).val = 4 := by decide +kernel

-- out of bounds
example : (quad1.get 4).val = 0 := by decide +kernel

/-! ## Reference view roundtrip: `toRefKWord64` -/

-- The reference view of pair1 has size 2
example : (toRefKWord64 pair1).size = 2 := by decide +kernel

-- The reference view agrees on word 0
example : (toRefKWord64 pair1).get? 0 = some 0xDEADBEEF_CAFEBABE := by decide +kernel

-- The reference view agrees on word 1
example : (toRefKWord64 pair1).get? 1 = some 0x0102030405060708 := by decide +kernel

/-! ## `set` correctness via kernel -/

-- set word 0
private def pair1' := pair1.set 0 ⟨0xFFFFFFFFFFFFFFFF, by norm_num⟩
example : (pair1'.get 0).val = 0xFFFFFFFFFFFFFFFF := by decide +kernel
-- word 1 unchanged
example : (pair1'.get 1).val = 0x0102030405060708 := by decide +kernel

/-! ## `fin64ToUInt64` / `uint64ToFin64` roundtrip -/

example : fin64ToUInt64 ⟨0xABCDEF0123456789, by norm_num⟩ = 0xABCDEF0123456789 := by
  decide +kernel

example : (uint64ToFin64 0xDEAD_BEEF).val = (0xDEAD_BEEF : UInt64).toNat := by
  decide +kernel

end Silmaril.Words.Pack.Tests

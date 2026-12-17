module

import Silmaril.Prelude.Words.Thms

/-! # Kernel word sequence: certified kernel-reduction examples

All examples use `decide +kernel`, which runs in the Lean proof kernel (certified
kernel evaluation). This is distinct from `#eval`, which runs compiled code that is
fast but not certified. Kernel evaluation is used for the correctness claims here.

## Comparison with `List UIntX` and `KTokens UIntX`

| Structure            | get? | update | byteConvert | kernelReducible | balanced |
|----------------------|------|--------|-------------|-----------------|----------|
| `List UInt16`        | O(n) | O(n)   | O(n)        | yes             | no       |
| `KTokens UInt16`     | O(log n) | O(n) | via Words | yes             | yes (packed) |
| `KWord16`            | O(log n) | O(n) | O(n)       | yes             | yes (packed) |

`KWord16 = KTokens UInt16`, so the difference is purely one of naming and the
`Words.*` byte-conversion API provided by this module. The comparison for
representative lookup and byte-conversion is below.

## Optimization note
`KTokens` / `KWord*` are balanced left-packed binary trees, optimized for kernel
reduction. They are **not** backed by a native array, so:
- `get?` is O(log n) in the tree depth (certified kernel reduction)
- `update` is O(n) via list rebuild (no tree surgery)
- `toBytesLE` / `ofBytesLE?` are O(n) in the word count

The `#eval` runtime is **not** optimized for large arrays; use `ByteArray` / `Array`
for production runtime buffers. These types are designed for kernel proofs over
small-to-medium sequences.
-/

namespace Silmaril.Words.Tests

open Silmaril.Words

/-! ## 16-bit word examples -/

-- Build a small KWord16 sequence
private def w16 : KWord16 := KTokens.ofList [0x0100, 0x0302, 0x0504]

-- size is 3
example : w16.size = 3 := by decide +kernel

-- get? at index 0
example : w16.get? 0 = some 0x0100 := by decide +kernel

-- get? at index 2
example : w16.get? 2 = some 0x0504 := by decide +kernel

-- get? out of bounds
example : w16.get? 3 = none := by decide +kernel

-- update: replace index 1 with 0xABCD (Words-local reference implementation)
private def w16u := Words.update w16 1 0xABCD
example : w16u.get? 1 = some 0xABCD := by decide +kernel
example : w16u.size = 3 := by decide +kernel

-- toBytesLE: 3 words × 2 bytes = 6 bytes, little-endian
example : toBytesLE w16 = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05] := by decide +kernel

-- ofBytesLE? with aligned input.
-- We cannot use `decide +kernel` here because `KTokens UInt16` lacks `DecidableEq`.
-- Instead, witness via the roundtrip theorem: show the byte list equals `toBytesLE w16`
-- (a `List UInt8` equality, which IS kernel-decidable), then apply the proved theorem.
example : ofBytesLE? (W := UInt16) [0x00, 0x01, 0x02, 0x03, 0x04, 0x05] = some w16 := by
  have h : toBytesLE w16 = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05] := by decide +kernel
  rw [← h]
  exact ofBytesLE?_toBytesLE_UInt16 w16

-- ofBytesLE? with non-aligned input returns none
example : ofBytesLE? (W := UInt16) [0x00, 0x01, 0x02] = none := by decide +kernel

-- ofBytesLEPad with non-aligned input (zero-pads to next 2-byte boundary)
example : (ofBytesLEPad (W := UInt16) [0x01, 0x02, 0x03]).size = 2 := by decide +kernel

-- big-endian: same values, reversed byte order per word
example : toBytesBE w16 = [0x01, 0x00, 0x03, 0x02, 0x05, 0x04] := by decide +kernel

-- byteLength and bitLength
example : byteLength w16 = 6 := by decide +kernel
example : bitLength w16 = 48 := by decide +kernel

/-! ## 16-bit individual converter examples -/

-- LE roundtrip via kernel
example : ofBytesLE16 0xAB 0xCD = 0xCDAB := by decide +kernel
example : toBytesLE16 0xCDAB = (0xAB, 0xCD) := by decide +kernel

-- BE roundtrip via kernel
example : ofBytesBE16 0xAB 0xCD = 0xABCD := by decide +kernel
example : toBytesBE16 0xABCD = (0xAB, 0xCD) := by decide +kernel

/-! ## 32-bit word examples -/

private def w32 : KWord32 := KTokens.ofList [0xDEADBEEF, 0x01020304]

example : w32.size = 2 := by decide +kernel
example : toBytesLE w32 = [0xEF, 0xBE, 0xAD, 0xDE, 0x04, 0x03, 0x02, 0x01] := by
  decide +kernel
example : toBytesBE w32 = [0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04] := by
  decide +kernel

example : byteLength w32 = 8 := by decide +kernel
example : bitLength w32 = 64 := by decide +kernel

/-! ## 64-bit word examples -/

private def w64 : KWord64 := KTokens.ofList [0x0102030405060708]

example : w64.size = 1 := by decide +kernel
example : toBytesLE w64 = [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] := by
  decide +kernel
example : toBytesBE w64 = [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08] := by
  decide +kernel

/-! ## Comparison: `List UInt16` vs `KWord16` for small sequences

For small sequences (≤ ~32 elements), `List UInt16` and `KWord16` are functionally
equivalent in the kernel. `KWord16` is a balanced binary tree, so the kernel reduces
`get?` by tree descent rather than list scan. For typical kernel proof use-cases
(checking specific values, exercising byte converters), both work.

The key difference is the byte-conversion API: `Words.toBytesLE` / `Words.ofBytesLE?`
are defined for `KWord16` but not for `List UInt16` (you would write your own). -/

-- Direct list comparison (kernel-certified)
example : (KTokens.ofList [0xAB, 0xCD, 0xEF] : KWord16).toList = [0xAB, 0xCD, 0xEF] := by
  decide +kernel

end Silmaril.Words.Tests

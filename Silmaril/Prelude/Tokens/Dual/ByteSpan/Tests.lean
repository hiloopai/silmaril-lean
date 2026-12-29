module

import Silmaril.Prelude.Tokens.Dual.ByteSpan.Thms

/-! # Tests: `tokenSpanToByteSpan?`

All tests use `decide` checked by the kernel.  They cover:
1. Normal (positive-width) token spans
2. Empty span (length 0) → empty byte span
3. At-end span (reaching ts.size)
4. Zero-width tokens: indexed boundaries share byte offsets
5. Span over all-zero-width tokens → empty byte span
6. Out-of-range span → `none`
7. Byte membership: `getByByte?` within a projected byte span
8. Indexed boundary non-uniqueness with zero-width tokens -/

open Silmaril

private def sample : KDTokens Nat :=
  KDTokens.ofList [(10, 3), (20, 2), (30, 4), (40, 1), (50, 5)]
-- Token widths: 3, 2, 4, 1, 5; total = 15
-- Prefix sums:  0, 3, 5, 9, 10, 15

-- Normal span: tokens 1..2 (widths 2, 4) → bytes [3, 9)
example : sample.tokenSpanToByteSpan? ⟨1, 2⟩ = some ⟨3, 6⟩ := by decide +kernel

-- Empty span at start → byte span of length 0
example : sample.tokenSpanToByteSpan? ⟨0, 0⟩ = some ⟨0, 0⟩ := by decide +kernel

-- Empty span at interior boundary
example : sample.tokenSpanToByteSpan? ⟨3, 0⟩ = some ⟨9, 0⟩ := by decide +kernel

-- Empty span at end (at ts.size)
example : sample.tokenSpanToByteSpan? ⟨5, 0⟩ = some ⟨15, 0⟩ := by decide +kernel

-- Full span
example : sample.tokenSpanToByteSpan? ⟨0, 5⟩ = some ⟨0, 15⟩ := by decide +kernel

-- At-end span: last two tokens (widths 1, 5) → bytes [9, 15)
-- Token 3 has width 1 starting at prefixSum(3)=9; token 4 has width 5 → total 6 bytes
example : sample.tokenSpanToByteSpan? ⟨3, 2⟩ = some ⟨9, 6⟩ := by decide +kernel

-- Out-of-range: span.stop = 6 > ts.size = 5
example : sample.tokenSpanToByteSpan? ⟨0, 6⟩ = none := by decide +kernel
example : sample.tokenSpanToByteSpan? ⟨4, 2⟩ = none := by decide +kernel

-- Zero-width tokens: indexed boundary non-uniqueness
-- Tokens: (10, 0), (20, 3), (30, 0), (40, 2)
-- Prefix sums: 0, 0, 3, 3, 5
private def withZeros : KDTokens Nat :=
  KDTokens.ofList [(10, 0), (20, 3), (30, 0), (40, 2)]

-- Token span [0, 1) = zero-width token only → empty byte span [0, 0)
example : withZeros.tokenSpanToByteSpan? ⟨0, 1⟩ = some ⟨0, 0⟩ := by decide +kernel

-- Token span [1, 2) = positive-width token (20, 3) → byte span [0, 3)
example : withZeros.tokenSpanToByteSpan? ⟨1, 1⟩ = some ⟨0, 3⟩ := by decide +kernel

-- Token span [2, 3) = zero-width token only → empty byte span [3, 3)
example : withZeros.tokenSpanToByteSpan? ⟨2, 1⟩ = some ⟨3, 0⟩ := by decide +kernel

-- Token span [0, 2) includes one zero-width and one positive-width → byte span [0, 3)
example : withZeros.tokenSpanToByteSpan? ⟨0, 2⟩ = some ⟨0, 3⟩ := by decide +kernel

-- Boundary non-uniqueness: prefixSum 0 = prefixSum 1 = 0 and prefixSum 2 = prefixSum 3 = 3
-- (tokens 0 and 2 have zero width)
example : withZeros.val.prefixByteSum 0 = 0 := by decide +kernel
example : withZeros.val.prefixByteSum 1 = 0 := by decide +kernel  -- boundary 0 = boundary 1
example : withZeros.val.prefixByteSum 2 = 3 := by decide +kernel
example : withZeros.val.prefixByteSum 3 = 3 := by decide +kernel  -- boundary 2 = boundary 3

-- All-zero-width span → empty byte span
private def allZero : KDTokens Nat :=
  KDTokens.ofList [(10, 0), (20, 0), (30, 0)]

example : allZero.tokenSpanToByteSpan? ⟨0, 3⟩ = some ⟨0, 0⟩ := by decide +kernel
example : allZero.tokenSpanToByteSpan? ⟨1, 2⟩ = some ⟨0, 0⟩ := by decide +kernel

-- Byte membership: getByByte? within projected span returns a value
-- withZeros: token span [0, 2) → byte span [0, 3)
-- byte 0 → (20, 3) [the first positive-width token]
example : withZeros.getByByte? 0 = some (20, 3) := by decide +kernel
example : withZeros.getByByte? 1 = some (20, 3) := by decide +kernel
example : withZeros.getByByte? 2 = some (20, 3) := by decide +kernel

-- getByByte? beyond the byte span returns none
example : withZeros.getByByte? 5 = none := by decide +kernel

-- sample: getByByte? examples
example : sample.getByByte? 3 = some (20, 2) := by decide +kernel  -- byte 3 in token-1 span [3,5)
example : sample.getByByte? 7 = some (30, 4) := by decide +kernel  -- byte 7 in token-2 span [5,9)
example : sample.getByByte? 15 = none         := by decide +kernel  -- past end

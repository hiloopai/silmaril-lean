module

import Silmaril.Numeric.Superaccumulator.Binned.Delivery.Thms

/-! Kernel checks of sparse merges and one final delivery, including flags. -/

namespace Silmaril.Numeric.Superaccumulator.Binned

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def z : Binary16 := ⟨0#_⟩
private def u : Binary16 := ⟨1#_⟩
private def top : Binary16 := ⟨0x7bff#_⟩
private def inf : Binary16 := ⟨0x7c00#_⟩
private def nan : Binary16 := ⟨0x7e00#_⟩
private def invalid : Result Binary16 := ⟨nan, { invalidOperation := true }⟩

-- Nonfinite terms affect the summary and global count without a bin deposit.
private def left := accumulate .binary16 .sum [inf, u]
private def right := accumulate .binary16 .sum [-inf, nan, -u]
example : (left.merge right).count = 5 ∧
    (left.merge right).bins.toList = [(0, ⟨2, 0⟩)] ∧
    (left.merge right).finish rn = invalid := by decide +kernel

example : sumWith rn [⟨0xfe01#_⟩, inf] = ⟨nan, {}⟩ := by decide +kernel
example : dotWith rn [(nan, ⟨0x7c01#_⟩)] = invalid := by decide +kernel
example : dotWith rn [(z, inf)] = invalid := by decide +kernel
example : dotWith rn [(-inf, top)] = ⟨-inf, {}⟩ := by decide +kernel

example : sumWith .towardNegative [] = ⟨z, {}⟩ := by decide +kernel
example : dotWith rn [(-z, u)] = ⟨-z, {}⟩ := by decide +kernel
example : sumWith .towardNegative [top, -top] = ⟨-z, {}⟩ := by decide +kernel

-- A tie just above 1 in binary16.
private def tie : List Binary16 := [⟨0x3c00#_⟩, ⟨0x1000#_⟩]
example : sumWith rn tie = ⟨⟨0x3c00#_⟩, { inexact := true }⟩ ∧
    sumWith .nearestTiesToAway tie = ⟨⟨0x3c01#_⟩, { inexact := true }⟩ := by
  decide +kernel

example : dotWith .towardZero [(top, top)] = ⟨top, { overflow := true, inexact := true }⟩ := by
  decide +kernel

-- Two overflowing products cancel across workers. Only the tiny residual rounds.
private def big : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def dots := (accumulate .binary64 .dot [(big, big), (tiny, tiny)]).merge
  (accumulate .binary64 .dot [(-big, big)])
example : dots.bins.toList = [(0, ⟨1, 1⟩), (4090, ⟨2, 0⟩)] ∧
    dots.finish .towardPositive = ⟨tiny, { underflow := true, inexact := true }⟩ := by
  decide +kernel

end Silmaril.Numeric.Superaccumulator.Binned

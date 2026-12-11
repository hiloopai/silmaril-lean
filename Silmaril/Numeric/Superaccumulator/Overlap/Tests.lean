module

import Silmaril.Numeric.Superaccumulator.Overlap.Thms

/-! # Kernel checks on overlapping updates, delayed sweeps and capacity -/

namespace Silmaril.Numeric.Superaccumulator.Overlap

private def tiny : Finite64 := ⟨false, 0, 1⟩
private def largest : Finite64 := ⟨false, 2046, 0xfffffffffffff⟩
private def worst : Finite64 := ⟨true, 32, 0xfffffffffffff⟩

example : largest.units = maxTerm ∧ largest.index = 63 := by decide +kernel
example : (⟨false, 0, 0xfffffffffffff⟩ : Finite64).units + tiny.units =
    (⟨false, 1, 0⟩ : Finite64).units := by decide +kernel
example : (⟨true, 0, 0⟩ : Finite64).units = 0 := by decide +kernel

-- Two adjacent alignments straddling a chunk boundary.
example : worst.index = 0 ∧ worst.low = -(2 ^ 31) ∧ worst.high = -(2 ^ 52 - 1) :=
  by decide +kernel
example : ({ worst with exp := 33 }).index = 1 ∧
    ({ worst with exp := 33 }).low = -(radix - 1) := by decide +kernel

example : sweep [radix, radix - 1, 0] 0 = [0, 0, 1] := by decide +kernel
example : sweep [-radix - 1, 0, 0] 0 = [radix - 1, radix - 2, -1] := by decide +kernel
example : (normalize (push empty { tiny with sign := true })).chunks =
    List.replicate 66 (radix - 1) ++ [-1] := by decide +kernel

-- Construct the unswept prefix directly to exercise both sides of the schedule
-- without asking the kernel to reduce thousands of recursive list updates.
private def beforeLast : Block :=
  ⟨(2046 * worst.low) :: (2046 * worst.high) :: List.replicate 65 0, 2046, 2046⟩

private def last := push beforeLast worst
private def next := push last worst

example : last.pending = budget ∧ last.chunks[1]? = some (2047 * worst.high) :=
  by decide +kernel
example : next.pending = 1 ∧ next.count = 2048 ∧ value next.chunks = 2048 * worst.units :=
  by decide +kernel
example : next.chunks[0]? = some 0 ∧ next.chunks[66]? = some (-1) := by decide +kernel

private def full : Block := { empty with count := capacity }

example : accumulate? empty [] = some empty ∧ accumulate? full [tiny] = none :=
  by decide +kernel
example : merge? full empty = some full ∧ merge? full (push empty tiny) = none :=
  by decide +kernel
example : (merge? (push (push empty largest) tiny) (push empty { largest with sign := true })).map
    (fun b => (b.count, b.pending, value b.chunks)) = some (3, 0, 1) := by decide +kernel

end Silmaril.Numeric.Superaccumulator.Overlap

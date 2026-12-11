module

import Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Thms

/-! # Kernel checks of partial and full transfers to overlapping chunks -/

namespace Silmaril.Numeric.Superaccumulator.Overlap.Transfer

open Buffered Ieee754

private def x : Binary64 := ⟨0x820fffffffffffff#_⟩
private def k := key x
private def two := [x, x].foldl Batch.push {}

-- Two negative encodings wrap. Their repeated header must still be removed.
example : two.word = 0x041ffffffffffffe#64 ∧ fractions two k = 2 * (2 ^ 52 - 1) :=
  by decide +kernel
example : (flush? {} k two).map (fun p => p.1.read) = some (sumState [x, x]) :=
  by decide +kernel

-- 4096 identical words by modular multiplication. Offset 31 needs all three digits.
private def full : Batch := ⟨4096 * raw x, 4096⟩

example : (halves full k).2 = 2 ^ 33 - 1 ∧ digits full k 31 = ⟨0, 0xfffff800, 0xffffffff⟩ :=
  by decide +kernel
example : (flush? {} k full).map (fun (a, b) => (a.read.total, a.block.count, a.block.pending, b)) =
    some (4096 * scalarTerm x, 4096, 1, {}) := by decide +kernel

-- Sweep a negative tail just before injecting a full bin. The pending
-- counter counts transfers while the capacity guard counts original words.
private def due : Packed.Acc :=
  ⟨⟨-1 :: List.replicate 66 0, capacity - 4096, budget⟩, .finite true⟩

example : (flush? due k full).map (fun (a, _) =>
    (a.read.total, a.block.count, a.block.pending, a.block.chunks[66]?)) =
    some (4096 * scalarTerm x - 1, capacity, 1, some (-1)) := by decide +kernel
example : flush? (due.add x) k full = none ∧ flush? due k {} = some (due, {}) :=
  by decide +kernel
example : flush? {} 2047 {} = none ∧ flush? {} 4095 {} = none ∧ flush? {} 4096 {} = none ∧
    flush? {} k { full with used := 4097 } = none := by decide +kernel

private def nz : Binary64 := ⟨0x8000000000000000#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def top : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def small := Packed.Acc.add (Packed.Acc.add {} (-top)) tiny

example : (flush? {} (key nz) ([nz, -tiny].foldl Batch.push {})).map
    (fun p => p.1.read.total) = some (-1) := by decide +kernel
example : (flush? {} (key nz) (Batch.push {} nz)).map
    (fun p => p.1.read.finish .nearestTiesToEven) = some ⟨nz, {}⟩ := by decide +kernel
example : (flush? small (key top) (Batch.push {} top)).map
    (fun p => p.1.read.finish .nearestTiesToEven) = some ⟨tiny, {}⟩ := by decide +kernel

end Silmaril.Numeric.Superaccumulator.Overlap.Transfer

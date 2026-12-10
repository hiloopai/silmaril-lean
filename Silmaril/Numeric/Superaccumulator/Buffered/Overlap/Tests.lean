module

import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
meta import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs

/-! # Local transfers, capacity guards and two-level packed sums -/

namespace Silmaril.Numeric.Superaccumulator.Buffered.Overlap

open Ieee754 Silmaril.Numeric.Superaccumulator.Overlap

private def rn := RoundingMode.nearestTiesToEven
private def tiny : Binary64 := ⟨1#_⟩
private def top : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def pz : Binary64 := ⟨0#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def nan : Binary64 := ⟨0x7ff8000000000000#_⟩

-- Maximal fractions in a full normal batch need 65 bits before alignment.
private def full : Batch := ⟨0xfffffffffffff000#64, 4096⟩

example : (transfer empty 2080 full).chunks.take 3 = [0, -(2 ^ 32 - 2048), -(2 ^ 32 - 1)] ∧
    (transfer empty 2046 full).chunks.drop 63 = [0, 2 ^ 32 - 512, 2 ^ 30 - 1, 0] :=
  by decide +kernel

-- A negative subnormal partial word wraps. Early transfer preserves the other bin.
private def early := ([-tiny, one, -tiny, -tiny].foldl Buffer.add {}).flush 2048

example : early.small.chunks.head? = some (-3) ∧ early.small.count = 3 ∧ early.count = 4 ∧
    early.bins.size = 1 ∧ (early.flush 2048).small.pending = 1 ∧
    (early.add (-one)).settle.read.finish rn = ⟨⟨0x8000000000000003#_⟩, {}⟩ :=
  by decide +kernel

-- An exhausted budget triggers a sweep before the next triple of additions.
private def exhausted : Block := ⟨-1 :: List.replicate 66 0, 2047, 2047⟩
private def swept := transfer exhausted 0 (({} : Batch).push tiny)

example : swept.pending = 1 ∧ swept.count = 2048 ∧
    swept.chunks.head? = some radix ∧ value swept.chunks = 0 := by decide +kernel

-- Compare the entire block after a sweep and a maximal negative transfer.
example : Transfer.flush? ⟨exhausted, {}⟩ 2080 full =
    some (⟨transfer exhausted 2080 full, .finite true⟩, {}) := by decide +kernel

-- Only the raw block primitive charges for an explicitly supplied empty batch.
example : (transfer empty 0 {}).pending = 1 ∧
    (Transfer.transfer {} 0 {}).block.pending = 0 ∧
    (({} : Buffer).flush 0).small.pending = 0 := by decide +kernel

-- Capacity belongs to original inputs, even while a word is still buffered.
private def almost : Buffer :=
  { small := { empty with count := capacity - 1 }, count := capacity - 1 }

example : (almost.extend? [tiny]).map (fun a => a.settle.block.count) = some capacity ∧
    ((almost.add tiny).extend? [nan]).isNone = true := by decide +kernel

private def groups : Packed.Tree :=
  .join (.batch [top, top]) (.join (.batch [tiny, -top]) (.batch [-top]))

example : (run? groups).map (fun a => a.read.finish rn) = some ⟨tiny, {}⟩ := by decide +kernel

example : sumWith? rn [top, top] = some ⟨inf, { overflow := true, inexact := true }⟩ ∧
    sumWith? rn [one, ⟨0x3ca0000000000000#_⟩] = some ⟨one, { inexact := true }⟩ :=
  by decide +kernel

example : sumWith? rn [-pz, -pz] = some ⟨-pz, {}⟩ ∧
    sumWith? .towardNegative [one, -one] = some ⟨-pz, {}⟩ ∧
    sumWith? .towardNegative [] = some ⟨pz, {}⟩ := by decide +kernel

example : (sum? [inf, nan]).map (fun a => (a.block.count, a.block.pending)) = some (2, 0) ∧
    sumWith? rn [inf, -inf, nan] = some ⟨nan, { invalidOperation := true }⟩ ∧
    sumWith? rn [⟨0x7ff0000000000001#_⟩] = some ⟨nan, { invalidOperation := true }⟩ :=
  by decide +kernel

-- A real rollover, then two partial transfers. A full batch costs just one slot.
#guard
  let a := (tiny :: List.replicate 4097 top).foldl Buffer.add {}
  let b := a.settle
  decide (a.small.count = 4096 ∧ a.small.pending = 1 ∧ a.bins.size = 2 ∧
    b.block.count = 4098 ∧ b.block.pending = 3 ∧ b.read.total = 4097 * scalarTerm top + 1)

-- 2048 distinct live bins require a sweep in the final drain.
#guard
  let xs := -pz :: (List.range 2047).map (fun e => (⟨.ofNat _ (e * 2 ^ 52 + 1)⟩ : Binary64))
  let a := xs.foldl Buffer.add {}
  let b := a.settle
  decide (a.bins.size = 2048 ∧ b.block.pending = 1 ∧ b.read = sumState xs)

end Silmaril.Numeric.Superaccumulator.Buffered.Overlap

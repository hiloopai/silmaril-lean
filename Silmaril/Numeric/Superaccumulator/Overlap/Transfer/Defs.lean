module

public import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Buffered.Defs

/-! # Bounded transfer from a wrapping sign/exponent batch to signed chunks -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Overlap.Transfer

open Buffered

/-- Correct a partial batch entirely in the unsigned word ring. -/
def fractions (b : Batch) (i : Nat) : Nat :=
  (b.word + BitVec.ofNat 64 (limit - b.used) * BitVec.ofNat 64 i * BitVec.ofNat 64 (2 ^ 52)).toNat

/-- Restore the implicit bits in the upper half, in units of 2^32. -/
def halves (b : Batch) (i : Nat) : Nat × Nat :=
  let f := fractions b i
  let hidden := if exponent i = 0 then 0 else b.used * 2 ^ 20
  (f % 2 ^ 32, f / 2 ^ 32 + hidden)

/-- Split before shifting. The middle digit combines disjoint bit ranges. -/
def digits (b : Batch) (i r : Nat) : Limbs :=
  let p := halves b i
  let d := 2 ^ (32 - r)
  let s := 2 ^ r
  ⟨p.1 % d * s, p.1 / d + p.2 % d * s, p.2 / d⟩

/-- Only positions j, j+1 and j+2 change. -/
def inject (cs : List Int) (j : Nat) (neg : Bool) (t : Limbs) : List Int :=
  let cs := deposit cs j (signed neg t.lo) (signed neg t.mid)
  deposit cs (j + 1) 0 (signed neg t.hi)

/-- Specification only. Empty batches carry no sign. -/
def batchState (b : Batch) (i : Nat) : Dense :=
  ⟨b.grid i, b.used, if b.used = 0 then {} else .finite (negative i)⟩

/-- Requires a finite key and a represented batch. Charge one pending
deposit for the whole nonempty batch, counting each input towards capacity. -/
def transfer (a : Packed.Acc) (i : Nat) (b : Batch) : Packed.Acc :=
  if b.used = 0 then a else
    let p := prepare a.block
    let s := keyShift i
    let cs := inject p.chunks (s / 32) (negative i) (digits b i (s % 32))
    ⟨⟨cs, a.block.count + b.used, p.pending + 1⟩, a.summary.merge (.finite (negative i))⟩

/-- Clear the batch on success. The caller supplies a valid sink and
a batch belonging to this key, as in `Buffered.Acc.Valid`. -/
def flush? (a : Packed.Acc) (i : Nat) (b : Batch) : Option (Packed.Acc × Batch) :=
  if i < 4096 ∧ exponent i ≠ 2047 ∧ b.used ≤ limit ∧ a.block.count + b.used ≤ capacity then
    some (transfer a i b, {})
  else none

end Silmaril.Numeric.Superaccumulator.Overlap.Transfer

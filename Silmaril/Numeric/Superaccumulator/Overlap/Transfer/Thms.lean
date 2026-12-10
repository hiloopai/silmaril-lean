module

public import Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Defs
public import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Thms
public import Silmaril.Numeric.Superaccumulator.Buffered.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer.Digits
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer.Sink

/-! # Exact, single-deposit transfer from the shared buffered batches -/

public section

namespace Silmaril.Numeric.Superaccumulator.Overlap.Transfer

open Buffered Ieee754

variable {b : Batch} {i f r : Nat}

theorem fractions_exact (h : b.Rep i f) : fractions b i = f :=
  Proofs.Numeric.Superaccumulator.Overlap.Transfer.fractions_exact h

theorem halves_spec (h : b.Rep i f) :
    let p := halves b i
    p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 33 ∧ p.1 + 2 ^ 32 * p.2 = b.coefficient i :=
  Proofs.Numeric.Superaccumulator.Overlap.Transfer.halves_spec h

/-- Transfers inherit all three 32-bit bounds and placement from `Buffered.limbs_spec`. -/
theorem digits_eq (h : b.Rep i f) (hr : r < 32) : digits b i r = b.limbs i r :=
  Proofs.Numeric.Superaccumulator.Overlap.Transfer.digits_eq h hr

theorem inject_triple (pre post : List Int) (a m c : Int) (neg : Bool) (t : Limbs) :
    inject (pre ++ a :: m :: c :: post) pre.length neg t =
      pre ++ (a + signed neg t.lo) :: (m + signed neg t.mid) :: (c + signed neg t.hi) :: post := by
  induction pre <;> simp_all [inject, deposit]

/-- Both pair updates fit, including the intermediate list, for one pending charge. -/
theorem inject_spec (h : b.Rep i f) (he : exponent i ≠ 2047)
    {a : Block} (ha : Valid a) (hp : a.pending < budget) :
    let j := keyShift i / 32
    let t := digits b i (keyShift i % 32)
    let cs := inject a.chunks j (negative i) t
    (∀ c ∈ deposit a.chunks j (signed (negative i) t.lo) (signed (negative i) t.mid), fits64 c) ∧
    cs.length = Overlap.width ∧ bounded cs (room (a.pending + 1)) ∧
      value cs = value a.chunks + b.grid i :=
  Proofs.Numeric.Superaccumulator.Overlap.Transfer.inject_spec h he ha hp

theorem transfer_spec (h : b.Rep i f) (he : exponent i ≠ 2047)
    {a : Packed.Acc} (ha : Valid a.block) (hc : a.block.count + b.used ≤ capacity) :
    Valid (transfer a i b).block ∧ (transfer a i b).read = a.read.merge (batchState b i) :=
  Proofs.Numeric.Superaccumulator.Overlap.Transfer.transfer_spec h he ha hc

theorem flush_spec (h : b.Rep i f) (hi : i < 4096) (he : exponent i ≠ 2047)
    {a : Packed.Acc} (ha : Valid a.block) (hc : a.block.count + b.used ≤ capacity) :
    ∃ c, flush? a i b = some (c, {}) ∧ Valid c.block ∧ c.read = a.read.merge (batchState b i) :=
  ⟨_, ite_eq_left ⟨hi, he, h.1, hc⟩, transfer_spec h he ha hc⟩

theorem flush_reject (a : Packed.Acc) (i : Nat) (b : Batch) :
    flush? a i b = none ↔
      4096 ≤ i ∨ exponent i = 2047 ∨ limit < b.used ∨ capacity < a.block.count + b.used := by
  simp only [flush?]
  split <;> simp_all
  omega

/-- Transfer accounts for every packed input and its sign, even on exact zero. -/
theorem flush_batch {a : Packed.Acc} (ha : Valid a.block) (xs : List Binary64)
    (hi : i < 4096) (he : exponent i ≠ 2047) (hk : ∀ x ∈ xs, key x = i)
    (hn : xs.length ≤ limit) (hc : a.block.count + xs.length ≤ capacity) :
    ∃ c, flush? a i (xs.foldl Batch.push {}) = some (c, {}) ∧
      Valid c.block ∧ c.read = a.read.merge (sumState xs) :=
  Proofs.Numeric.Superaccumulator.Overlap.Transfer.flush_batch ha xs hi he hk hn hc

end Silmaril.Numeric.Superaccumulator.Overlap.Transfer

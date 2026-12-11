module

public import Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Defs
import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Thms
import Silmaril.Numeric.Superaccumulator.Buffered.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Chunks
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Blocks
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer.Digits

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer

open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Superaccumulator.Buffered
open Silmaril.Numeric.Superaccumulator.Overlap Silmaril.Numeric.Superaccumulator.Overlap.Transfer

variable {b : Batch} {i f r : Nat}

theorem inject_spec (h : b.Rep i f) (he : exponent i ≠ 2047)
    {a : Block} (ha : Valid a) (hp : a.pending < budget) :
    let j := keyShift i / 32
    let t := digits b i (keyShift i % 32)
    let cs := inject a.chunks j (negative i) t
    (∀ c ∈ deposit a.chunks j (signed (negative i) t.lo) (signed (negative i) t.mid), fits64 c) ∧
    cs.length = Overlap.width ∧ bounded cs (room (a.pending + 1)) ∧
      value cs = value a.chunks + b.grid i := by
  let j := keyShift i / 32
  let t := digits b i (keyShift i % 32)
  have hj : j + 2 < a.chunks.length := by
    rw [ha.length]
    have := keyShift_le he
    unfold j Overlap.width
    omega
  have ht := limbs_spec h (offset := keyShift i % 32) (by omega)
  rw [← digits_eq h (by omega)] at ht
  have digit (x : Nat) (hx : x < 2 ^ 32) : within (signed (negative i) x) radix := by
    unfold within signed radix
    split <;> omega
  have h₁ := deposit_bounded j ha.digits (digit t.lo ht.1) (digit t.mid ht.2.1)
  have h₂ := deposit_bounded (j + 1) h₁ (show within 0 radix by unfold within radix; omega)
    (digit t.hi ht.2.2.1)
  refine ⟨?_, by simp only [inject, deposit_length, ha.length], ?_, ?_⟩
  · intro c hc
    have := h₁ c hc
    unfold within room radix budget fits64 at *
    omega
  · intro c hc
    have := h₂ c hc
    unfold within room radix at *
    omega
  · unfold inject
    rw [deposit_value _ _ _ _ (by rw [deposit_length]; exact hj),
      deposit_value _ _ _ _ (by exact Nat.lt_trans (Nat.lt_succ_self _) hj),
      zero_add, add_assoc, placement h]

set_option exponentiation.threshold 2045 in
private theorem grid_bound (h : b.Rep i f) (he : exponent i ≠ 2047) :
    within (b.grid i) (b.used * maxTerm) := by
  have hm : b.coefficient i ≤ b.used * (2 ^ 53 - 1) := (coefficient_le h).trans
    (Nat.mul_le_mul_left _ (by unfold leading; split <;> omega))
  have hu := Nat.mul_le_mul hm (Nat.pow_le_pow_right (n := 2) (by decide) (keyShift_le he).1)
  rw [Nat.mul_assoc] at hu
  have ha := Int.ofNat_le.mpr hu
  rw [Int.natCast_mul b.used] at ha
  have eq : b.grid i = signed (negative i) (b.coefficient i * 2 ^ keyShift i) := by
    simp [Batch.grid, align, signed, ite_mul]
  rw [eq]
  unfold within maxTerm signed
  split <;> omega

theorem transfer_spec (h : b.Rep i f) (he : exponent i ≠ 2047)
    {a : Packed.Acc} (ha : Valid a.block) (hc : a.block.count + b.used ≤ capacity) :
    Valid (transfer a i b).block ∧ (transfer a i b).read = a.read.merge (batchState b i) := by
  have hm := grid_bound h he
  by_cases h0 : b.used = 0
  · have hz : b.grid i = 0 := by simp [h0, within] at hm; omega
    have hr : batchState b i = {} := by simp [batchState, hz, h0]
    simpa [transfer, h0, hr, merge_empty] using ha
  obtain ⟨v, p, e⟩ := prepare_spec ha
  obtain ⟨_, hw, hd, hv⟩ := inject_spec h he v p
  rw [e] at hv
  simp only [transfer, h0, ↓reduceIte]
  refine ⟨⟨hw, hc, p, hd, ?_⟩, ?_⟩
  · simp only [hv, Int.natCast_add, Int.add_mul]
    have := ha.magnitude
    unfold within at *
    omega
  · simp only [Packed.Acc.read, State.merge, batchState, h0, ↓reduceIte, hv]

open Silmaril.Numeric.Ieee754

private theorem summary_eq (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (he : exponent i ≠ 2047) :
    (sumState xs).summary = if xs.length = 0 then {} else .finite (negative i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hs : scalarSummary x = .finite (negative i) := by
      have hm : Std.Interchange.binary64.expMax = 2047 := by decide
      simp only [scalarSummary, fields_eq x, hk x (by simp), hm, he, ↓reduceIte]
    have ht := ih (fun y hy => hk y (List.mem_cons_of_mem _ hy))
    rw [sumState, reduce_cons]
    change (scalarSummary x).merge (sumState xs).summary = _
    rw [hs, ht]
    by_cases hz : xs.length = 0 <;> simp [hz, Summary.merge, Summary.finite]

theorem batchState_eq (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (hn : xs.length ≤ limit) (he : exponent i ≠ 2047) :
    batchState (xs.foldl Batch.push {}) i = sumState xs := by
  rw [batchState, batch_grid xs hk hn he, (batch_spec xs hk hn).1,
    ← summary_eq xs hk he, ← sumState_total, ← (sumState_capacity xs).1]

theorem flush_batch {a : Packed.Acc} (ha : Valid a.block) (xs : List Binary64)
    (hi : i < 4096) (he : exponent i ≠ 2047) (hk : ∀ x ∈ xs, key x = i)
    (hn : xs.length ≤ limit) (hc : a.block.count + xs.length ≤ capacity) :
    ∃ c, flush? a i (xs.foldl Batch.push {}) = some (c, {}) ∧
      Valid c.block ∧ c.read = a.read.merge (sumState xs) := by
  obtain ⟨n, h⟩ := batch_spec xs hk hn
  obtain ⟨v, e⟩ := transfer_spec h he ha (by rwa [n])
  exact ⟨_, ite_eq_left ⟨hi, he, h.1, by rwa [n]⟩, v, by rw [e, batchState_eq xs hk hn he]⟩

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer

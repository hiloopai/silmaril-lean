module

public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
import Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Thms
import Mathlib.Tactic.Ring

/-! # Signed limb placement, word safety and the magnitude of a batch -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap
open Silmaril.Numeric.Superaccumulator.Buffered Silmaril.Numeric.Superaccumulator.Buffered.Overlap

variable {i f : ℕ} {b : Batch} {s : Block}

/-- Read the magnitude invariant of the shared transfer into an empty sink. -/
theorem batch_bound (hb : b.Rep i f) (he : exponent i ≠ 2047) :
    within (b.grid i) (b.used * maxTerm) := by
  have hc : empty.count + b.used ≤ capacity := by
    simpa [empty] using hb.1.trans (show limit ≤ capacity by decide)
  obtain ⟨hv, hz⟩ := Transfer.transfer_spec (a := {}) hb he empty_valid hc
  have h₀ : ({} : Packed.Acc).read = {} := by decide +kernel
  rw [h₀, Silmaril.Numeric.Superaccumulator.empty_merge] at hz
  have hm := hv.magnitude
  change within (Transfer.transfer {} i b).read.total
    ((Transfer.transfer {} i b).read.count * maxTerm) at hm
  rw [hz] at hm
  exact hm

theorem limbs_exact (hb : b.Rep i f) :
    let t := b.limbs i (keyShift i % 32)
    let sign := signed (negative i)
    radix ^ (keyShift i / 32) * (sign t.lo + radix * (sign t.mid + radix * sign t.hi)) =
      b.grid i := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (limbs_place hb (keyShift i))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_mul] at h
  dsimp only
  unfold signed Batch.grid align radix
  split
  · rw [neg_mul, ← h]
    ring
  · rw [← h]
    ring

/-- The fused traversal changes exactly the same digits as the two deposits. -/
private theorem deposit3_eq_inject (cs : List ℤ) (j : ℕ) (neg : Bool) (t : Limbs)
    (hj : j + 2 < cs.length) :
    deposit3 cs j (signed neg t.lo) (signed neg t.mid) (signed neg t.hi) =
      Transfer.inject cs j neg t := by
  induction j generalizing cs with
  | zero =>
    match cs with
    | [] | [_] | [_, _] => simp at hj
    | _ :: _ :: _ :: _ => simp [deposit3, Transfer.inject, deposit]
  | succ j ih =>
    cases cs with
    | nil => simp at hj
    | cons a cs =>
      simp only [deposit3, ih cs (by simp at hj; omega), Transfer.inject, deposit]

private theorem prepare_spec (h : Valid s) :
    Valid (prepare s) ∧ (prepare s).pending < budget ∧
      value (prepare s).chunks = value s.chunks := by
  unfold prepare
  split
  · exact ⟨(normalize_spec h).1, by simp [normalize, budget], (normalize_spec h).2.2⟩
  · exact ⟨h, by have := h.pending; omega, rfl⟩

private theorem chunks_eq (hs : Valid s) (he : exponent i ≠ 2047) :
    (transfer s i b).chunks = Transfer.inject (prepare s).chunks (keyShift i / 32)
      (negative i) (Transfer.digits b i (keyShift i % 32)) := by
  apply deposit3_eq_inject
  rw [(prepare_spec hs).1.length]
  have := (keyShift_le he).1
  unfold width
  omega

theorem packed_transfer_eq {a : Packed.Acc} (ha : Valid a.block)
    (he : exponent i ≠ 2047) (hn : b.used ≠ 0) :
    Transfer.transfer a i b = ⟨transfer a.block i b, a.summary.merge (.finite (negative i))⟩ := by
  simp only [Transfer.transfer, hn, ↓reduceIte, ← chunks_eq ha he]
  rfl

theorem transfer_spec (hs : Valid s) (hb : b.Rep i f) (he : exponent i ≠ 2047)
    (hc : s.count + b.used ≤ capacity) :
    Valid (transfer s i b) ∧ value (transfer s i b).chunks = value s.chunks + b.grid i := by
  obtain ⟨ha, hp, hv⟩ := prepare_spec hs
  obtain ⟨_, hn, hd, hz⟩ := Transfer.inject_spec hb he ha hp
  rw [← chunks_eq hs he] at hn hd hz
  rw [hv] at hz
  refine ⟨⟨hn, hc, hp, hd, ?_⟩, hz⟩
  rw [hz]
  have := batch_bound hb he
  have := hs.magnitude
  simp only [transfer, Nat.cast_add, add_mul, within] at *
  omega

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

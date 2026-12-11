module

public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
import Silmaril.Numeric.Superaccumulator.Buffered.Thms
import Silmaril.Numeric.Superaccumulator.Overlap.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Transfer
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Accounting

/-! # Refinement of the raw-word buffer, including early and automatic transfers -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Superaccumulator
open Silmaril.Numeric.Superaccumulator.Overlap
open Silmaril.Numeric.Superaccumulator.Buffered Silmaril.Numeric.Superaccumulator.Buffered.Overlap

theorem initial_valid : ({} : Buffer).Valid := by
  exact ⟨by simp [Buffer.project, Acc.Valid], empty_valid, rfl, Nat.zero_le _⟩

theorem flush_spec {a : Buffer} (ha : a.Valid) (i : ℕ) :
    (a.flush i).Valid ∧ (a.flush i).project.drain = a.project.drain := by
  cases hb : a.bins[i]? with
  | none => simpa [Buffer.flush, hb] using ha
  | some b =>
    obtain ⟨_, he, _, f, hf⟩ := ha.bins i b hb
    have hn := held_split a.bins i
    simp only [hb, Option.getD_some] at hn
    have bal := ha.balance
    have hc := ha.total
    obtain ⟨hv, hz⟩ := transfer_spec ha.small hf he (by omega)
    have proj : (a.flush i).project = a.project.flush i := by
      simp only [Buffer.flush, Buffer.project, Acc.flush, hb, Option.getD_some, hz]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [proj]; exact valid_flush ha.bins i
    · simpa only [Buffer.flush, hb] using hv
    · simp only [Buffer.flush, hb, transfer]; omega
    · simpa only [Buffer.flush, hb] using hc
    · rw [proj, Buffered.flush_spec]

private theorem count_special {s : Block} (h : Valid s) (hc : s.count < capacity) :
    Valid { s with count := s.count + 1 } := by
  refine ⟨h.length, hc, h.pending, h.digits, ?_⟩
  have := h.magnitude
  have hm : 0 ≤ maxTerm := Int.natCast_nonneg _
  simp only [within, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at *
  omega

theorem add_spec {a : Buffer} (ha : a.Valid) (hc : a.count < capacity) (x : Binary64) :
    (a.add x).Valid ∧ (a.add x).project = a.project.add x := by
  have bal := ha.balance
  have bins := (Buffered.add_spec ha.bins x).1
  by_cases he : exponent (key x) = 2047
  · have proj : (a.add x).project = a.project.add x := by
      simp only [Buffer.add, Buffer.project, Acc.add, he, ↓reduceIte]
    refine ⟨⟨proj.symm ▸ bins, ?_, ?_, ?_⟩, proj⟩
    · simp only [Buffer.add, he, ↓reduceIte]
      exact count_special ha.small (by omega)
    · simp only [Buffer.add, he, ↓reduceIte]; omega
    · simpa only [Buffer.add, he, ↓reduceIte] using Nat.succ_le_of_lt hc
  let b := a.bins[key x]?.getD {}
  have hn : held a.bins = b.used + held (a.bins.erase (key x)) := held_split _ _
  have hf : ∃ f, b.Rep (key x) f := by
    unfold b
    cases hb : a.bins[key x]? with
    | none => exact ⟨0, rep_empty _⟩
    | some v => exact (ha.bins _ _ hb).2.2.2
  obtain ⟨f, hf⟩ := hf
  obtain ⟨hv, hz⟩ := transfer_spec ha.small hf he (by omega)
  have proj : (a.add x).project = a.project.add x := by
    unfold Buffer.project
    simp only [Buffer.add, Acc.add, he, ↓reduceIte, Batch.next]
    by_cases full : (a.bins[key x]?.getD {}).used = limit
    · simp only [full, ↓reduceIte]
      rw [hz]
    · simp only [full, ↓reduceIte, add_zero]
  refine ⟨⟨proj.symm ▸ bins, ?_, ?_, ?_⟩, proj⟩
  · simp only [Buffer.add, he, ↓reduceIte]
    split
    · exact hv
    · exact ha.small
  · simp only [Buffer.add, he, ↓reduceIte, held_insert, Batch.push]
    unfold b at hn
    split
    · simp only [transfer]; omega
    · omega
  · simpa only [Buffer.add, he, ↓reduceIte] using Nat.succ_le_of_lt hc

theorem fold_spec (xs : List Binary64) {a : Buffer} (ha : a.Valid)
    (hc : a.count + xs.length ≤ capacity) :
    let b := xs.foldl Buffer.add a
    b.Valid ∧ b.project.drain = a.project.drain.merge (sumState xs) := by
  induction xs generalizing a with
  | nil => exact ⟨ha, (merge_empty _).symm⟩
  | cons x xs ih =>
    rw [List.length_cons] at hc
    obtain ⟨hv, hp⟩ := add_spec ha (by omega) x
    have hn : (a.add x).count = a.count + 1 := by
      simp only [Buffer.add]
      split <;> rfl
    obtain ⟨hv', hz⟩ := ih hv (by rw [hn]; omega)
    refine ⟨hv', ?_⟩
    rw [List.foldl_cons, hz, hp, (Buffered.add_spec ha.bins x).2, merge_assoc]
    exact congrArg _ (reduce_cons ofScalar x xs).symm

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

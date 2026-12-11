module

public import Silmaril.Numeric.Superaccumulator.Buffered.Defs
import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Batch
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Bins

/-! # Preservation of the dense observation throughout a buffered run -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Superaccumulator
open Silmaril.Numeric.Superaccumulator.Buffered

theorem flush_spec (a : Acc) (i : ℕ) : (a.flush i).drain = a.drain := by
  simp only [Acc.flush, Acc.drain, add_assoc, ← pending_split]

theorem valid_flush {a : Acc} (h : a.Valid) (i : ℕ) : (a.flush i).Valid := by
  intro j b hj
  simp only [Acc.flush, Std.ExtTreeMap.getElem?_erase] at hj
  split at hj
  · contradiction
  · exact h j b hj

theorem merge_spec (a b : Acc) : (a.merge b).drain = a.drain.merge b.drain := by
  simp only [Acc.merge, Acc.drain, show pending ∅ = 0 from rfl, add_zero]

private theorem lookup_rep {a : Acc} (h : a.Valid) (i : ℕ) :
    ∃ f, (a.bins[i]?.getD {}).Rep i f := by
  cases he : a.bins[i]? with
  | none => exact ⟨0, rep_empty i⟩
  | some b => exact (h i b he).2.2.2

theorem add_spec {a : Acc} (h : a.Valid) (x : Binary64) :
    (a.add x).Valid ∧ (a.add x).drain = a.drain.merge (ofScalar x) := by
  by_cases he : exponent (key x) = 2047
  · simp only [Acc.add, he, ↓reduceIte]
    refine ⟨h, ?_⟩
    simp only [Acc.drain, State.merge, ofScalar, scalarTerm_eq, he, ↓reduceIte, add_zero]
  obtain ⟨f, hf⟩ := lookup_rep h (key x)
  obtain ⟨hb, hz⟩ := next_spec hf x rfl he
  simp only [Acc.add, he, ↓reduceIte]
  constructor
  · intro j b hj
    by_cases e : key x = j
    · subst j
      simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hj
      subst b
      exact ⟨key_lt x, he, hb⟩
    · apply h
      simpa [Std.ExtTreeMap.getElem?_insert, e] using hj
  · have hs : scalarSummary x = Summary.finite (negative (key x)) := by
      simp only [scalarSummary, fields_eq, show Std.Interchange.binary64.expMax = 2047 from rfl,
        he, ↓reduceIte]
    simp only [Acc.drain, State.merge, ofScalar, pending_insert, hs]
    rw [pending_split a.bins (key x)]
    congr 1
    omega

theorem collect_run (xs : List Binary64) : Run xs (collect xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton xs x ih =>
    simpa only [collect, List.foldl_append, List.foldl_cons, List.foldl_nil] using Run.add x ih

theorem run_spec {xs : List Binary64} {a : Acc} (h : Run xs a) :
    a.Valid ∧ a.drain = sumState xs := by
  induction h with
  | empty => exact ⟨by simp [Acc.Valid], rfl⟩
  | add x _ ih =>
    obtain ⟨hv, he⟩ := add_spec ih.1 x
    refine ⟨hv, ?_⟩
    rw [he, ih.2, sumState, sumState, reduce_append, reduce_cons]
    exact congrArg _ (merge_empty _).symm
  | flush i _ ih => exact ⟨valid_flush ih.1 i, (flush_spec _ i).trans ih.2⟩
  | merge _ _ ih₁ ih₂ =>
    refine ⟨by simp [Acc.Valid, Acc.merge], ?_⟩
    rw [merge_spec, ih₁.2, ih₂.2]
    exact (reduce_append ofScalar _ _).symm
  | perm _ hp ih => exact ⟨ih.1, ih.2.trans (reduce_perm ofScalar hp)⟩

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered

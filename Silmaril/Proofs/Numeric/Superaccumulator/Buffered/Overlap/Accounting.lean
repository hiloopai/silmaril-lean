module

public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Transfer

/-! # Accounting for the original inputs still held in live batches -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap
open Silmaril.Numeric.Superaccumulator.Buffered Silmaril.Numeric.Superaccumulator.Buffered.Overlap

private theorem distinct (m : Bins) : m.toList.Nodup := by
  apply m.distinct_keys_toList.imp
  rintro x y h rfl
  simp at h

theorem held_split (m : Bins) (i : ℕ) :
    held m = (m[i]?.getD {}).used + held (m.erase i) := by
  cases h : m[i]? with
  | none =>
    have e : m.erase i = m := by
      apply Std.ExtTreeMap.ext_getElem?
      intro j
      by_cases hj : i = j
      · subst j; simp [h]
      · simp [Std.ExtTreeMap.getElem?_erase, hj]
    simp [e]
  | some b =>
    have hp : m.toList.Perm ((i, b) :: (m.erase i).toList) := by
      apply (List.perm_ext_iff_of_nodup (distinct m) (by simp [distinct])).mpr
      rintro ⟨j, v⟩
      by_cases e : i = j
      · subst j; simp [h, eq_comm]
      · simp [Std.ExtTreeMap.getElem?_erase, e, Ne.symm e]
    exact (hp.map (fun p => p.2.used)).sum_eq.trans (List.sum_cons ..)

theorem held_insert (m : Bins) (i : ℕ) (b : Batch) :
    held (m.insert i b) = b.used + held (m.erase i) := by
  have e : (m.insert i b).erase i = m.erase i := by
    apply Std.ExtTreeMap.ext_getElem?
    intro j
    by_cases h : i = j <;>
      simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, h]
  rw [held_split (m.insert i b) i, e]
  simp

private theorem fold_transfer (xs : List (ℕ × Batch)) (s : Block) (hs : Valid s)
    (h : ∀ p ∈ xs, exponent p.1 ≠ 2047 ∧ ∃ f, p.2.Rep p.1 f)
    (hc : s.count + (xs.map (fun p => p.2.used)).sum ≤ capacity) :
    let t := xs.foldl (fun z p => transfer z p.1 p.2) s
    Valid t ∧ t.count = s.count + (xs.map (fun p => p.2.used)).sum ∧
      value t.chunks = value s.chunks + (xs.map (fun p => p.2.grid p.1)).sum := by
  induction xs generalizing s with
  | nil => simp [hs]
  | cons p xs ih =>
    obtain ⟨he, _, hb⟩ := h p (by simp)
    simp only [List.map_cons, List.sum_cons] at hc
    obtain ⟨ht, hv⟩ := transfer_spec hs hb he (by omega)
    have hn : (transfer s p.1 p.2).count = s.count + p.2.used := rfl
    obtain ⟨hu, hm, hz⟩ := ih _ ht (fun q hq => h q (.tail _ hq)) (by rw [hn]; omega)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hm, hz, hv, hn, add_assoc,
      and_true]
    exact hu

theorem settle_spec {a : Buffer} (ha : a.Valid) :
    Valid a.settle.block ∧ a.settle.read = a.project.drain := by
  have hs : ∀ p ∈ a.bins.toList, exponent p.1 ≠ 2047 ∧ ∃ f, p.2.Rep p.1 f := by
    rintro ⟨i, b⟩ hp
    have hb : a.bins[i]? = some b := by simpa using hp
    have := ha.bins i b hb
    exact ⟨this.2.1, this.2.2.2⟩
  have hc : a.small.count + held a.bins ≤ capacity := ha.balance.le.trans ha.total
  obtain ⟨hv, hn, hz⟩ := fold_transfer a.bins.toList a.small ha.small hs hc
  have hp : pending a.bins = (a.bins.toList.map (fun p => p.2.grid p.1)).sum := by
    rw [pending, Std.ExtTreeMap.foldl_eq_foldl_toList, List.sum_eq_foldl, List.foldl_map]
  unfold Buffer.settle
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine ⟨hv, ?_⟩
  simp only [Packed.Acc.read, Buffer.project, Acc.drain, hp, hz, hn, ← ha.balance, held]

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

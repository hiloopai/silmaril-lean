module

public import Silmaril.Formats.Compression.Zstd.FseTable.Defs
import Silmaril.Formats.Compression.Zstd.FseTable.Sort.Thms
import Init.Omega

public section

/-! Completeness of the FSE table builder: a valid distribution and its
decoding table, in the relation, are built exactly. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Complete

open Silmaril.Formats.Compression.Zstd.FseTable
open Silmaril.Formats.Compression.Zstd.FseTable.Internal

private theorem validate_complete {limits : Limits} {dist : Distribution}
    (valid : dist.Valid limits) : validate limits dist = .ok () := by
  obtain ⟨low, high, symbols, weights, active, mass⟩ := valid
  have lowOk : ¬ (dist.log < 5 ∨ limits.logCap < dist.log) := by omega
  have weightsOk : (dist.weights.all fun weight => decide (-1 ≤ weight)) = true := by
    simpa using weights
  simp [validate, lowOk, Nat.not_lt.mpr symbols, weightsOk, Nat.not_lt.mpr active, mass]

/-- The state-sorted placements are the layout's ordering: both are sorted
permutations of the placements, and states are distinct. -/
private theorem sorted_eq {dist : Distribution} {ordered : List (Nat × Nat)}
    (perm : ordered.Perm (placements dist)) (keys : ordered.map Prod.fst = List.range dist.size) :
    sortByState (placements dist) = ordered := by
  rw [sortByState_eq_mergeSortByState, mergeSortByState]
  have trans : ∀ (a b c : Nat × Nat), decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
      decide (a.1 ≤ c.1) = true := by
    intro a b c h₁ h₂; simp only [decide_eq_true_eq] at *; omega
  have total : ∀ (a b : Nat × Nat), (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have sortedMerge := List.pairwise_mergeSort trans total (placements dist)
  have sortedOrdered : ordered.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) := by
    have strict : (ordered.map Prod.fst).Pairwise (· < ·) := keys ▸ List.pairwise_lt_range
    rw [List.pairwise_map] at strict
    exact strict.imp fun h => by simp only [decide_eq_true_eq]; omega
  apply List.Perm.eq_of_pairwise _ sortedMerge sortedOrdered
    ((List.mergeSort_perm _ _).trans perm.symm)
  intro a b memA memB ab ba
  have memA' : a ∈ ordered := perm.symm.subset ((List.mergeSort_perm _ _).subset memA)
  have same : a.1 = b.1 := by simp only [decide_eq_true_eq] at ab ba; omega
  have atKey : ∀ x ∈ ordered, ∃ h : x.1 < ordered.length, ordered[x.1] = x := by
    intro x member
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem member
    have lengths : (ordered.map Prod.fst).length = (List.range dist.size).length := by rw [keys]
    have hk' : k < (ordered.map Prod.fst).length := by simpa using hk
    have entry := List.getElem_of_eq keys hk'
    simp only [List.getElem_map, List.getElem_range] at entry
    simp only [entry]
    exact ⟨hk, trivial⟩
  obtain ⟨ha, ea⟩ := atKey a memA'
  obtain ⟨hb, eb⟩ := atKey b memB
  rw [← ea, ← eb]
  simp only [same]

private theorem assemble_complete {dist : Distribution} {table : Table}
    (wire : TableWire dist table) (formed : table.WellFormed dist) :
    assemble dist = .ok table := by
  obtain ⟨symbols, ⟨ordered, perm, keys, rfl⟩, log, rows⟩ := wire
  obtain ⟨_, _, rowsValid, counts⟩ := formed
  have sorted := sorted_eq perm keys
  have rowsOk : ((ordered.map Prod.snd).mapIdx (rowFor dist (ordered.map Prod.snd))).all
      (fun row => decide (row.Valid dist)) = true := by
    rw [← rows]
    exact List.all_eq_true.mpr fun row member => decide_eq_true (rowsValid row member)
  have countsOk : (dist.weights.zipIdx.all fun (weight, symbol) =>
      (((ordered.map Prod.snd).mapIdx (rowFor dist (ordered.map Prod.snd))).map Row.symbol).count
        symbol == slots weight) = true := by
    rw [← rows]
    apply List.all_eq_true.mpr
    rintro ⟨weight, symbol⟩ member
    exact beq_iff_eq.mpr (counts symbol weight (List.mem_zipIdx_iff_getElem?.mp member))
  cases table with
  | mk tableLog tableRows =>
    simp only at log rows
    simp only [assemble, sorted, keys, ne_eq, not_true_eq_false, ite_false, rowsOk, countsOk,
      Bool.not_true, Bool.false_eq_true, log, rows]

/-- Completeness of `build`: a valid distribution and a well-formed table of
the relation are built exactly. -/
theorem build_complete {limits : Limits} {dist : Distribution} {table : Table}
    (valid : dist.Valid limits) (wire : TableWire dist table) (formed : table.WellFormed dist) :
    build limits dist = .ok table := by
  simp [build, validate_complete valid, assemble_complete wire formed, bind, Except.bind]

/-- Predefined mode selects the RFC table without consuming input. -/
theorem selectPredefined_complete {limits : Limits} {alphabet : Alphabet} {input : List UInt8}
    {table : Table} (valid : (predefined alphabet).Valid limits)
    (wire : TableWire (predefined alphabet) table)
    (formed : table.WellFormed (predefined alphabet)) :
    selectPredefined limits alphabet 0 input = .ok (table, input) := by
  simp [selectPredefined, build_complete valid wire formed, Except.map]

end Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Complete

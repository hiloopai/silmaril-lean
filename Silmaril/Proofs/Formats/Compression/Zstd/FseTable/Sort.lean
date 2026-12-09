module

public import Silmaril.Formats.Compression.Zstd.FseTable.Sort.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Sort

open Silmaril.Formats.Compression.Zstd.FseTable

theorem insertByState_split (placement : Nat × Nat) :
    ∀ (before after : List (Nat × Nat)),
      (∀ other ∈ before, ¬ placement.1 ≤ other.1) →
      (∀ other ∈ after, placement.1 ≤ other.1) →
      insertByState placement (before ++ after) = before ++ placement :: after
  | [], [], _, _ => rfl
  | [], next :: rest, _, later => by
    simp [insertByState, later next List.mem_cons_self]
  | other :: before, after, earlier, later => by
    have skip := earlier other List.mem_cons_self
    simp only [List.cons_append, insertByState, skip, ite_false]
    rw [insertByState_split placement before after
      (fun x h => earlier x (List.mem_cons_of_mem _ h)) later]

theorem sortByState_eq_mergeSortByState :
    ∀ placements, sortByState placements = mergeSortByState placements := by
  intro placements
  induction placements with
  | nil => simp [sortByState, mergeSortByState]
  | cons placement rest ih =>
    have trans : ∀ (a b c : Nat × Nat), decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
        decide (a.1 ≤ c.1) = true := by
      intro a b c h₁ h₂; simp only [decide_eq_true_eq] at *; omega
    have total : ∀ (a b : Nat × Nat), (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
      intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    obtain ⟨before, after, whole, tail, earlier⟩ :=
      List.mergeSort_cons trans total placement rest
    have sorted := List.pairwise_mergeSort trans total (placement :: rest)
    rw [whole, List.pairwise_append] at sorted
    have later : ∀ other ∈ after, placement.1 ≤ other.1 := by
      intro other h
      have := (List.pairwise_cons.mp sorted.2.1).1 other h
      simpa using this
    have earlier' : ∀ other ∈ before, ¬ placement.1 ≤ other.1 := by
      intro other h
      simpa using earlier other h
    simp only [sortByState, ih, mergeSortByState]
    rw [tail, insertByState_split placement before after earlier' later, whole]

end Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Sort

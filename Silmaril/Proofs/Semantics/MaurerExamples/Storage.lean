module

public import Silmaril.Semantics.MaurerExamples.Storage.Defs

/-! Support bounds for admissible memories. -/

public section

namespace Silmaril.Proofs.Semantics.MaurerExamples

open Silmaril.Semantics.MaurerExamples.Bank

theorem splice (s t : State) (v : Option Nat → Nat)
    (hv : ∀ m, v m = s.val m ∨ v m = t.val m) : v ∈ memories := by
  constructor
  · rcases hv none with h | h
    · rw [h]
      exact s.property.1
    · rw [h]
      exact t.property.1
  · apply (s.property.2.union t.property.2).subset
    intro i hi
    rcases hv (some i) with h | h
    · exact Or.inl (fun hz => hi (h.trans hz))
    · exact Or.inr (fun hz => hi (h.trans hz))

theorem finiteDiff (s t : State) : {m | s.val m ≠ t.val m}.Finite := by
  apply (((s.property.2.union t.property.2).image some).insert none).subset
  rintro (_ | i) hi
  · exact Set.mem_insert _ _
  · refine Or.inr ⟨i, ?_, rfl⟩
    by_cases h : s.val (some i) = 0
    · exact Or.inr (fun ht => hi (h.trans ht.symm))
    · exact Or.inl h

end Silmaril.Proofs.Semantics.MaurerExamples

module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms

public section

namespace SSA.BaseObservations.Names.Proofs

open Nom
open scoped Pointwise

theorem supports_cells {N : Type} [DecidableEq N] [Infinite N] (guarded : Bool) (v : Val N) :
    FunSupports (↑(supp (𝔸 := N) v) : Set N)
      (fun x => if guarded = true ∧ x ∈ supp (𝔸 := N) v
        then ∅ else ({Heap.single x v} : Set (Heap N))) := by
  intro π h x
  have e : π • v = v := supp_supports v π h
  have k : π • x ∈ supp (𝔸 := N) v ↔ x ∈ supp (𝔸 := N) v := by
    nth_rw 1 [← e]
    rw [mem_supp_smul]
    change π⁻¹ • (π • x) ∈ supp v ↔ _
    rw [inv_smul_smul]
  simp only [k]
  split
  · exact Set.smul_set_empty
  · rw [Set.smul_set_singleton, Heap.smul_single, e]
    rfl

end SSA.BaseObservations.Names.Proofs

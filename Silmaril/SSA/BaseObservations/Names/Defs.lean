module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.BaseObservations.Ghost.Thms
import Silmaril.Proofs.SSA.BaseObservations.Family

/-! Examples for Neel Krishnaswami's λ_lab §§1, 3.8, 8.
See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

noncomputable section

namespace SSA.BaseObservations.Names

open Nom
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

/-- One cell with a fixed payload. The guarded version requires an
address fresh for the payload. The witness is the address. -/
def cells (guarded : Bool) (v : Val N) : Fam N N (Heap N) where
  sat x := if guarded = true ∧ x ∈ supp (𝔸 := N) v then ∅ else {Heap.single x v}
  fs := by exact ⟨supp v, Proofs.supports_cells guarded v⟩

/-- The right witness becomes available only when the named heap cell is present. -/
def frameChoice (l : N) : Fam N (Unit ⊕ Unit) (Heap N) :=
  ⟨Sum.elim (fun _ => {Heap.empty}) (fun _ => {Heap.single l (.num 0)}), {l}, by
    rintro π h (x | y)
    · simp [Heap.smul_empty]
    · simp [Heap.smul_single, h l (Finset.mem_singleton_self _)]⟩

end SSA.BaseObservations.Names

module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms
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

/-- Reuse the nominal finite-map algebra with agreement on the payload
and addition of shares. Both halves are unheld. -/
abbrev ShareHeap (N : Type) := FMap N (LCell N)

def half (x : N) : LCell N := ⟨1 / 2, false, x, by norm_num, by norm_num⟩

/-- The address is fixed and the payload is chosen by the inhale. -/
def halves (l : N) : Fam N N (ShareHeap N) :=
  ⟨fun x => {FMap.single l (half x)}, {l}, by
    intro π h x
    rw [Set.smul_set_singleton, FMap.smul_single, h l (Finset.mem_singleton_self l)]
    rfl⟩

end SSA.BaseObservations.Names

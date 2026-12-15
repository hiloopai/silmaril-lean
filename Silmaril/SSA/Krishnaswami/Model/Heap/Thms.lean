module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Algebra.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.Heap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Heap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Heap

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The support of a heap is its domain and the names that it stores. -/
theorem supp_eq (h : Heap 𝔸) : supp (𝔸 := 𝔸) h = h.dom ∪ h.rng :=
  proof_supp_eq h

/-- The names of a value in a heap are names of the heap. -/
theorem supp_val_subset {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) :
    supp (𝔸 := 𝔸) v ⊆ supp h := by
  rw [Val.supp_eq, supp_eq]
  exact (names_subset_rng e).trans Finset.subset_union_right

theorem dom_subset_supp (h : Heap 𝔸) : h.dom ⊆ supp (𝔸 := 𝔸) h := by
  rw [supp_eq]
  exact Finset.subset_union_left

/-- (W1) for heaps. -/
theorem w1 : NomSepAlg.W1 𝔸 (Heap 𝔸) :=
  proof_w1

end Heap

end SSA

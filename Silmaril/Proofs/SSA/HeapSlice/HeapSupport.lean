module

public import Silmaril.SSA.HeapSlice.ValueHeap.Algebra

public section

namespace Silmaril.SSA.HeapSlice.Proofs

open _root_.SSA _root_.SSA.Nom ValueHeap

variable {A V : Type} [DecidableEq A] {h g : ValueHeap A V}

theorem union_some (d : Disjoint h.dom g.dom) (a : A) (v : V) :
    (union h g).val a = some v ↔ h.val a = some v ∨ g.val a = some v := by
  by_cases ha : a ∈ h.dom
  · simp [absent (Finset.disjoint_left.mp d ha)]
  · simp [absent ha]

theorem names_union (d : Disjoint h.dom g.dom) (s : V → Finset A) :
    (union h g).names s = h.names s ∪ g.names s := by
  ext a
  simp only [ValueHeap.mem_names, union_dom, Finset.mem_union, union_some d, or_and_right,
    exists_or, or_left_comm, or_assoc]

variable [Nominal A V] [Infinite A]

theorem keys (h : ValueHeap A V) : h.dom ⊆ supp (𝔸 := A) h :=
  (Heap.dom_subset_supp h.shape).trans (supp_map_subset shape shape_smul h)

theorem stored {a : A} {v : V} (k : h.val a = some v) : supp (𝔸 := A) v ⊆ supp h := by
  apply supp_subset
  intro π fix
  have key : π a = a := fix _ (keys h (present k))
  have same := congrArg (fun t : ValueHeap A V => t.val a) (supp_supports h π fix)
  simpa [FinPerm.inv_apply_of_fixes key, k] using same

theorem heap_support (h : ValueHeap A V) : supp (𝔸 := A) h = h.names supp := by
  apply Finset.Subset.antisymm (supp_subset (ValueHeap.supports_names _ supp_supports))
  intro a ha
  rcases (ValueHeap.mem_names ..).mp ha with k | ⟨b, v, e, hv⟩
  · exact keys h k
  · exact stored e hv

end Silmaril.SSA.HeapSlice.Proofs

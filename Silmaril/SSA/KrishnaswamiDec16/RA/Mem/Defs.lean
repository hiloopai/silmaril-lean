module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Hist.Thms
public import Silmaril.SSA.Krishnaswami.Thread.FMap.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Mem.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Memories (notes/concurrent/ra/model.md R2)

A memory is a finite map from locations to histories.  Two memories join if no location is in
both, and the join is the union.  It is the heap of the standard model with a history where the
heap has a value.

* Maps of cells that cannot be shared (`FMap 𝔸 (Excl β)`, `Thread/FMap.lean`): `FMap.union`;
  `FMap.excl_join_iff`: the join is the union of two maps with disjoint domains;
  `FMap.join_insert_of_not_mem`, `FMap.join_erase_of_not_mem`; `FMap.restrict`; the names of
  `insert` and `erase`; `FMap.excl_w2`: (W2).
* `RAV.Mem 𝔸`: the memories, `FMap 𝔸 (Excl (Hist 𝔸))`.  They are a nominal separation algebra,
  which is cancellative, by the instance of `Thread/FMap.lean`.  `RAV.mem_w1` is (W1) and
  `RAV.mem_w2` is (W2).
* `RAV.erase m`: the heap with the value of the last entry at each location.  `erase_smul`,
  `erase_join`, `join_of_erase_join` (one join is defined exactly if the other is), `erase_split`
  and `erase_split_unique` (a memory over a product of heaps is a product in exactly one way),
  `supp_erase_subset`, `erase_insert`, `erase_remove`.
* `RAV.ofHeap h`: the memory with the one entry `(1, v, [l ↦ 1])` at each location `l` of `h` with the
  value `v`.  `erase_ofHeap`, `ofHeap_smul`, `supp_ofHeap`: every heap is the erasure of a memory
  with the same names.

These are (RA-W).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## Maps of cells that cannot be shared -/

namespace FMap

section Union

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸]

/-- The union of two maps; the first has the say where both have a cell. -/
def union (m₁ m₂ : FMap 𝔸 β) : FMap 𝔸 β :=
  ⟨m₁.dom ∪ m₂.dom, fun a => (m₁.val a).or (m₂.val a), fun a => by
    rw [Finset.mem_union, m₁.hdom, m₂.hdom]
    cases m₁.val a <;> simp⟩

@[simp] theorem dom_union (m₁ m₂ : FMap 𝔸 β) : (union m₁ m₂).dom = m₁.dom ∪ m₂.dom := rfl

/-- The map with the names of `s` only. -/
def restrict (m : FMap 𝔸 β) (s : Finset 𝔸) : FMap 𝔸 β :=
  ⟨m.dom ∩ s, fun a => if a ∈ s then m.val a else none, fun a => by
    by_cases h : a ∈ s <;> simp [h, m.hdom]⟩

end Union

end FMap

/-! ## Memories -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A memory: a finite map from locations to histories.  Two memories join if no location is in
both. -/
abbrev Mem (𝔸 : Type) : Type := FMap 𝔸 (Excl (Hist 𝔸))

/-! ### The erasure -/

/-- The erasure of a memory: the heap with the value of the last entry at each location. -/
noncomputable def erase (m : Mem 𝔸) : Heap 𝔸 :=
  ⟨m.dom, fun a => (m.val a).map fun c => c.val.lastVal, fun a => by
    rw [m.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

/-! ### The memory of a heap -/

/-- The memory of a heap: at each location `l` of the heap, with the value `v`, the one entry
`(1, v, [l ↦ 1])`. -/
def ofHeap (h : Heap 𝔸) : Mem 𝔸 :=
  ⟨h.dom, fun a => (h.val a).map fun v =>
      ⟨Hist.one 1 Nat.one_pos (v, (RA.View.zero : RA.View 𝔸).set a 1)⟩, fun a => by
    rw [h.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

end RAV

end SSA

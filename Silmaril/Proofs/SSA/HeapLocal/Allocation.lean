module

public import Silmaril.SSA.HeapLocal.Allocation.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool}

theorem cell_eq (v : Val A) {l m : A} (hl : l ∉ supp v) (hm : m ∉ supp v) :
    cell A b v l = cell A b v m := by
  let π := FinPerm.swap l m
  have fix : ∀ a ∈ supp (𝔸 := A) v, π a = a := fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun h => hl (h ▸ ha)) (fun h => hm (h ▸ ha))
  refine Local.ext rfl (congrArg Sum.inl (Res.mk_eq_mk.mpr ⟨π, ?_, ?_⟩))
  · exact Prod.ext (FinPerm.swap_apply_left l m) (supp_supports v π fix)
  · intro a ha
    change a ∈ supp (𝔸 := A) (l, v) at ha
    rw [supp_prod, supp_name] at ha
    constructor
    · intro h
      exact fix a ((Finset.mem_union.mp ha).resolve_left h)
    · change a ∈ ({l} : Finset A) ↔ π a ∈ ({m} : Finset A)
      simp only [Finset.mem_singleton]
      exact ⟨fun e => e ▸ FinPerm.swap_apply_left _ _, fun e =>
        π.toPerm.injective (e.trans (FinPerm.swap_apply_left _ _).symm)⟩

theorem newCell_eq (v : Val A) {l : A} (h : l ∉ supp v) : newCell A b v = cell A b v l := by
  exact cell_eq v (Infinite.exists_notMem_finset (supp (𝔸 := A) v)).choose_spec h

theorem newCell_smul (π : FinPerm A) (v : Val A) : newCell A b (π • v) = π • newCell A b v := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) v)
  have hm : π l ∉ supp (𝔸 := A) (π • v) := by simpa [supp_smul] using hl
  rw [newCell_eq v hl, newCell_eq _ hm]
  refine Local.ext (Heap.smul_empty π).symm ?_
  change _ = π • Out.ok {l} (l, v)
  rw [Out.smul_ok, Finset.map_singleton]; rfl

/-- There is no deterministic, finitely supported choice of an unused address on every heap. -/
theorem no_raw_allocator (f : Heap A → A) (h : FsFun A f) : ∃ w, f w ∈ w.dom := by
  obtain ⟨s, hs⟩ := h
  let w : Heap A := ⟨s, fun a => if a ∈ s then some (.num 0) else none, by simp⟩
  have hw : w.rng = ∅ := by
    ext a
    simp [Heap.mem_rng, w]
  have h' := Seg.supp_apply_subset hs w
  rw [supp_name, Heap.supp_eq, hw, Finset.union_empty, show w.dom = s from rfl, Finset.union_self] at h'
  exact ⟨w, h' (Finset.mem_singleton_self _)⟩

theorem alloc_at (v : Val A) (w : Heap A) (l : A) (hw : l ∉ supp w) (hv : l ∉ supp v) :
    Out.bind (onExtensions (newCell A false v) w) (fun p => Out.ok ∅ (p.1, p.2.1)) =
      Out.ok {l} (w.set l v, l) := by
  have hj := Heap.join_single (fun e => hw (Heap.dom_subset_supp w e)) v
  rw [newCell_eq v hv, onExtensions_join _ (SepAlg.join_comm (SepAlg.join_emp w))]
  change Out.bind (frame (pts A) (Out.ok {l} (l, v)) w) _ = _
  rw [frame_ok (X := pts A) (l, v) w (Finset.disjoint_singleton_left.mpr hw),
    Out.equivariant_bind_ok (by intro π p; simp; rfl), Out.hide_ok, Finset.union_empty]
  exact congrArg (fun h => Out.ok {l} (h, l)) (SepAlg.join_comm hj).2.symm

/-- At the empty global heap, a nonempty input footprint makes the canonical unit fail. -/
theorem canonical_unit_ne (b : Bool) {X : Obj A} (x : X) (h : (X.fp x).dom.Nonempty) :
    realise (HeapLocal.unit b X x) ≠ Global.pure x := by
  intro e
  have hn : ¬ ∃ g, SepAlg.Join (HeapLocal.unit b X x).heap g Heap.empty := by
    rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := h
    have ha' : a ∈ (Heap.empty : Heap A).dom := (Heap.join_dom hg).symm ▸ Finset.mem_union_left _ ha
    exact Finset.notMem_empty _ ha'
  have he := congrArg (fun c : Global A X => c.val Heap.empty) e
  change onExtensions (HeapLocal.unit b X x) Heap.empty = Out.ok ∅ (Heap.empty, x) at he
  rw [onExtensions, dite_eq_right hn] at he
  cases he

end Silmaril.SSA.HeapLocal.Proofs

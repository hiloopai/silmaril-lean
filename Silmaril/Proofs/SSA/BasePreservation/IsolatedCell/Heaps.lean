module

public import Silmaril.SSA.BasePreservation.IsolatedCell.Defs

/-! Compare a heap and the heap in which a single fresh name has moved. -/

public section
namespace SSA.BasePreservation.IsolatedCell.Proofs
open Nom SepAlg
open scoped ProdAlg

variable {N X : Type} [DecidableEq N] [Infinite N] [Nominal N X] {a : X} {w : Heap N} {y z : N}

theorem fixed (hy : y ∉ supp a) (hz : z ∉ supp a) : FinPerm.swap y z • a = a :=
  smul_eq_of_fixes_supp fun _ hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hy (e ▸ hb)) (fun e => hz (e ▸ hb))

omit [Infinite N] in
private theorem stored : y ∈ w.rng ↔ ∃ b, w.val b = some (.name y) := by
  simp only [Heap.rng, Finset.mem_biUnion]
  constructor
  · rintro ⟨b, _, k⟩
    cases v : w.val b with
    | none => simp [v] at k
    | some u =>
      cases u with
      | num => simp [v] at k
      | name c =>
        have e : y = c := by simpa [v] using k
        exact ⟨b, e.symm ▸ v⟩
  · rintro ⟨b, k⟩
    exact ⟨b, (w.hdom b).mpr (by simp [k]), by simp [k]⟩

theorem isolated_iff :
    Isolated y a w ↔ y ∈ w.dom ∧ y ∉ supp a ∧ ∀ b, b ≠ y → w.val b ≠ some (.name y) := by
  simp only [Isolated, supp_prod, Heap.supp_eq, Heap.erase_dom, Finset.mem_union, stored, not_or,
    Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and, not_exists,
    Heap.erase_val]
  constructor
  · rintro ⟨k, h, no⟩
    exact ⟨k, h, fun b e => by simpa only [ite_eq_right e] using no b⟩
  · rintro ⟨k, h, no⟩
    refine ⟨k, h, fun b => ?_⟩
    by_cases e : b = y
    · simp [e]
    · simpa only [ite_eq_right e] using no b e

theorem moved (π : FinPerm N) (h : Isolated y a w) : Isolated (π y) (π • a) (π • w) := by
  rw [Isolated, Heap.smul_dom, FinPerm.mem_map, ← Heap.smul_erase]
  change π⁻¹ (π y) ∈ w.dom ∧ π y ∉ supp (π • (a, w.erase y))
  simpa only [Isolated, mem_supp_smul, FinPerm.inv_apply_self] using h

/-- A link from another key would force conflicting values in the common extension. -/
theorem shared {f g t : Heap N} (live : y ∈ supp (a, w)) (hz : z ∉ supp (a, w))
    (ha : FinPerm.swap y z • a = a) (hf : Join f w t) (hg : Join g (FinPerm.swap y z • w) t) :
    Isolated y a w := by
  have ne : y ≠ z := fun e => hz (e ▸ live)
  rw [supp_prod, Finset.mem_union, not_or] at hz
  have hv : y ∉ supp a := by
    rw [← ha, mem_supp_smul, FinPerm.swap_inv, FinPerm.swap_apply_left]
    exact hz.1
  have no (b : N) (e : b ≠ y) (k : w.val b = some (.name y)) : False := by
    have mem := Heap.dom_subset_supp w ((w.hdom b).mpr (by simp [k]))
    have u : b ≠ z := fun eq => hz.2 (eq ▸ mem)
    have v : (FinPerm.swap y z • w).val b = some (.name z) := by
      rw [Heap.smul_val, FinPerm.swap_inv, FinPerm.swap_apply_of_ne_of_ne e u, k,
        Option.map_some, Val.smul_name, FinPerm.swap_apply_left]
    exact ne (Val.name.inj (Option.some.inj
      ((Heap.join_val (join_comm hf) k).symm.trans (Heap.join_val (join_comm hg) v))))
  refine isolated_iff.mpr ⟨?_, hv, no⟩
  rw [supp_prod, Finset.mem_union, Heap.supp_eq, Finset.mem_union] at live
  rcases live.resolve_left hv with h | h
  · exact h
  · obtain ⟨b, k⟩ := stored.mp h
    have e : b = y := Classical.byContradiction fun u => no b u k
    exact e ▸ (w.hdom b).mpr (by simp [k])

/-- Conversely one can own both cells at once. Removing either cell
leaves the other footprint. -/
theorem extend (h : Isolated y a w) (hz : z ∉ supp (a, w)) :
    FinPerm.swap y z • a = a ∧ ∃ f g t, Join f w t ∧ Join g (FinPerm.swap y z • w) t := by
  obtain ⟨k, safe⟩ := h
  rw [supp_prod, Finset.mem_union, not_or] at hz safe
  have ne : y ≠ z := fun e => hz.2 (e ▸ Heap.dom_subset_supp w k)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((w.hdom _).mp k)
  let b := w.erase y
  have by' : y ∉ b.dom := fun e => safe.2 (Heap.dom_subset_supp b e)
  have bz : z ∉ supp b := fun e => hz.2 (Heap.supp_erase_subset w y e)
  have eq : w = b.set y v := by
    apply Heap.ext_val
    funext l
    by_cases e : l = y <;> simp [b, Heap.set_val, Heap.erase_val, e, hv]
  let π := FinPerm.swap y z
  have movedHeap : π • w = b.set z (π • v) := by
    rw [eq, Heap.smul_set, fixed safe.2 bz, FinPerm.swap_apply_left]
  refine ⟨fixed safe.1 hz.1, _, Heap.single y v, w.set z (π • v),
    join_comm (Heap.join_single (fun e => hz.2 (Heap.dom_subset_supp w e)) _), ?_⟩
  rw [movedHeap, eq, Heap.set_comm b ne]
  exact join_comm (Heap.join_single (by simp [ne, by']) _)

end SSA.BasePreservation.IsolatedCell.Proofs

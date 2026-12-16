module

public import Silmaril.SSA.HeapSlice.ValueHeap.Defs

public section

namespace Silmaril.SSA.HeapSlice.Proofs

open _root_.SSA _root_.SSA.Nom ValueHeap

variable {A V : Type} [DecidableEq A] {h g : ValueHeap A V}

theorem mem_names (s : V → Finset A) (a : A) :
    a ∈ h.names s ↔ a ∈ h.dom ∨ ∃ b v, h.val b = some v ∧ a ∈ s v := by
  rw [names, Finset.mem_union, Finset.mem_biUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨b, hb, k⟩
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.mp ((h.hdom b).mp hb)
    exact ⟨b, v, e, by simpa [e] using k⟩
  · rintro ⟨b, v, e, k⟩
    exact ⟨b, present e, by simpa [e] using k⟩

theorem supports_names [Nominal A V] (s : V → Finset A)
    (hs : ∀ v, Supports (s v : Set A) v) : Supports (h.names s : Set A) h := by
  intro π fix
  have key (a : A) (ha : a ∈ h.dom) : π a = a := fix a (Finset.mem_union_left _ ha)
  have dom : (π • h).dom = h.dom := FinPerm.map_eq_of_fixes key
  apply ValueHeap.ext
  intro a
  cases e : h.val a with
  | none =>
    apply absent
    rw [dom, h.hdom, e]
    exact not_not.mpr rfl
  | some v =>
    have hv := hs v π fun b hb => fix b ((mem_names s b).mpr (.inr ⟨a, v, e, hb⟩))
    rw [smul_val, FinPerm.inv_apply_of_fixes (key a (present e)), e, Option.map_some, hv]

theorem union_comm (hd : Disjoint h.dom g.dom) : union h g = union g h := by
  apply ValueHeap.ext
  intro a
  by_cases ha : a ∈ h.dom
  · simp [absent (Finset.disjoint_left.mp hd ha)]
  · simp [absent ha]

theorem cancel {k w : ValueHeap A V} (j : IsJoin h g w) (j' : IsJoin k g w) : h = k := by
  apply ValueHeap.ext
  intro a
  by_cases ha : a ∈ g.dom
  · rw [absent (Finset.disjoint_right.mp j.1 ha), absent (Finset.disjoint_right.mp j'.1 ha)]
  · have e := congrArg (fun t : ValueHeap A V => t.val a) (j.2.symm.trans j'.2)
    simpa [absent ha] using e

theorem smul_single [Nominal A V] (π : FinPerm A) (a : A) (v : V) :
    π • single a v = single (π a) (π • v) := by
  apply ValueHeap.ext
  intro b
  have eq : π⁻¹ b = a ↔ b = π a := π.toPerm.symm_apply_eq
  simp only [smul_val, single, eq]
  split <;> rfl

end Silmaril.SSA.HeapSlice.Proofs

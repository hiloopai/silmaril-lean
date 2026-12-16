module

public import Silmaril.Proofs.SSA.DeadStorePremise.Choice

/-! A zero refill is always possible. Every nominal refill preserves the entire frame. -/

@[expose] public section
namespace SSA.DeadStorePremise.Proofs

open Nom Ref SepAlg Machine SSA.Std
open scoped Pointwise
noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {l : 𝔸} {g t : Heap 𝔸} {B : Finset 𝔸}

/-- Havoc may bind a new pointer. Its target key, however, is public. -/
private theorem key_mem (l : 𝔸) : l ∈ supp (𝔸 := 𝔸) (ptAnyF l) := by
  have k : Supports (↑(supp (𝔸 := 𝔸) (ptAnyF l)) : Set 𝔸) l := by
    intro π h
    have j : Heap.single l (.num 0) ∈ (ptAnyF l).sat PUnit.unit := ⟨_, rfl⟩
    obtain ⟨v, a⟩ := Fam.smul_mem h j
    rw [Heap.smul_single] at a
    have b := congrArg Heap.dom a
    rw [Heap.single_dom, Heap.single_dom] at b
    exact Finset.singleton_inj.mp b
  exact supp_subset k (by rw [Nom.supp_name]; exact Finset.mem_singleton_self _)

abbrev refill (l : 𝔸) := (model 𝔸).inhale .unit (ptAnyF l)

theorem refill_zero (h : l ∉ g.dom) :
    (model 𝔸).M.Exits (refill l) g ∅ PUnit.unit (g.set l (.num 0)) := by
  have j : supp (𝔸 := 𝔸) (PUnit.unit, Heap.single l (.num 0)) \ supp (ptAnyF l) = ∅ := by
    rw [supp_prod, supp_punit, Heap.supp_single, Val.supp_num, Finset.empty_union]
    exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr (key_mem l))
  have o : Res.mk ∅ (PUnit.unit, g.set l (.num 0)) ∈ inhaleSet (ptAnyF l) g := by
    refine ⟨PUnit.unit, _, _, ⟨.num 0, rfl⟩, Heap.join_single h (.num 0), ?_, ?_⟩
    · rw [j]; exact Finset.disjoint_empty_left _
    · rw [j]
  exact (exits_op_iff (a := inhaleA .unit (ptAnyF l))).mpr
    ⟨_, rfl, o, Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

theorem refill_cell {x : PUnit} (h : (model 𝔸).M.Exits (refill l) g B x t)
    (b : Disjoint B (supp (𝔸 := 𝔸) (ptAnyF l))) :
    ∃ v, t.val l = some v ∧ t = g.set l v := by
  obtain ⟨O, i, j, k, _, m⟩ := (exits_op_iff (a := inhaleA .unit (ptAnyF l))).mp h
  change some (inhaleSet (ptAnyF l) g) = some O at i
  obtain rfl := Option.some.inj i
  obtain ⟨_, ⟨v, rfl⟩, a, _⟩ := inhaleSet_mk Heap.w1 j k (Finset.disjoint_union_right.mpr ⟨m, b⟩)
  obtain ⟨r, _, s, _⟩ := of_join_single a
  exact ⟨v, r, s⟩

theorem hide (x : Bit) (h : Disjoint B (supp (𝔸 := 𝔸) t)) :
    Res.nu B (Res.mk ∅ (x, t)) = Res.mk ∅ (x, t) := by
  rw [Res.nu_mk, Finset.union_empty]
  apply Res.mk_congr
  rw [supp_prod, bit_support, Finset.empty_union]
  exact fun a ha => iff_of_false (fun j => Finset.disjoint_left.mp h j ha) (Finset.notMem_empty a)

end
end SSA.DeadStorePremise.Proofs

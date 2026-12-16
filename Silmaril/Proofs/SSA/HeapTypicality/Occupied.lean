module

public import Silmaril.SSA.HeapTypicality.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! Reconstruct each successful heap step from Krishnaswami's framed specifications. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {I : Implementation N}

private theorem exactSet {X : Type} {O : Set X} {o : X}
    (hne : O ≠ ∅) (h : ∀ x ∈ O, x = o) : O = {o} := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact Set.Subset.antisymm h (Set.singleton_subset_iff.mpr (h x hx ▸ hx))

private theorem unbind {X : Type} [Nominal N X] (x : X) {B : Finset N}
    (h : Disjoint B (supp x)) : Res.mk B x = Res.mk ∅ x := by
  rw [← Res.mk_inter_supp B x, Finset.disjoint_iff_inter_eq_empty.mp h]

theorem readAt (hs : I.Specified) {l : N} {w : Heap N} {v : Val N} (e : w.val l = some v) :
    I.machine.step ⟨.read, l⟩ w = some {Res.mk ∅ (v, w)} := by
  have hj := join_comm (join_erase_single e)
  obtain ⟨O, he, hn, hm⟩ := hs .read l v _ rfl _ _ hj
  refine he.trans (congrArg some (exactSet hn ?_))
  intro x hx
  obtain ⟨B, b, h', w', rfl, hd, hj', ⟨rfl, rfl⟩, _⟩ := hm x hx
  obtain rfl := join_func hj' hj
  apply unbind
  rw [supp_prod, Heap.w1 _ _ _ hj]
  exact hd.mono_right (by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto)

theorem writeAt (hs : I.Specified) {l : N} {w : Heap N} {u : Val N} (e : w.val l = some u) (v : Val N) :
    I.machine.step ⟨.write, (l, v)⟩ w = some {Res.mk ∅ (PUnit.unit, w.set l v)} := by
  have hj := join_comm (join_erase_single e)
  obtain ⟨O, he, hn, hm⟩ := hs .write (l, v) PUnit.unit _ ⟨u, rfl⟩ _ _ hj
  refine he.trans (congrArg some (exactSet hn ?_))
  intro x hx
  obtain ⟨B, b, h', w', rfl, hd, hj', hv, _⟩ := hm x hx
  change h' = Heap.single l v at hv
  subst h'
  have hjv := Heap.join_set hj (b := l) (by simp) v
  rw [set_single] at hjv
  obtain rfl := join_func hj' hjv
  change Res.mk B (PUnit.unit, w.set l v) = _
  apply unbind
  rw [supp_prod, supp_punit, Finset.empty_union, Heap.w1 _ _ _ hjv, Heap.supp_single]
  change Disjoint B (supp (l, v) ∪ _ ∪ _ ∪ _) at hd
  rw [supp_prod, supp_name] at hd
  exact hd.mono_right (by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto)

theorem freeAt (hs : I.Specified) {l : N} {w : Heap N} {u : Val N} (e : w.val l = some u) :
    I.machine.step ⟨.free, l⟩ w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
  have hj := join_comm (join_erase_single e)
  obtain ⟨O, he, hn, hm⟩ := hs .free l PUnit.unit _ ⟨u, rfl⟩ _ _ hj
  refine he.trans (congrArg some (exactSet hn ?_))
  intro x hx
  obtain ⟨B, b, h', w', rfl, hd, hj', hv, _⟩ := hm x hx
  change h' = emp at hv
  subst h'
  obtain rfl := join_func hj' (join_comm (join_emp (w.erase l)))
  change Res.mk B (PUnit.unit, w.erase l) = _
  apply unbind
  rw [supp_prod, supp_punit, Finset.empty_union]
  exact hd.mono_right Finset.subset_union_right

theorem allocAt (hs : I.Specified) (w : Heap N) (v : Val N) (l : N)
    (hl : l ∉ supp (𝔸 := N) w) (hv : l ∉ supp (𝔸 := N) v) :
    I.machine.step ⟨.alloc, v⟩ w = some {Res.mk {l} (l, w.set l v)} := by
  obtain ⟨O, he, hn, hm⟩ := hs .alloc v PUnit.unit emp rfl w w (join_comm (join_emp w))
  refine he.trans (congrArg some (exactSet hn ?_))
  intro x hx
  obtain ⟨B, b, h', w', rfl, hd, hj, he, _, hf⟩ := hm x hx
  change N at b
  change h' = Heap.single b v at he
  subst h'
  have hb : supp (𝔸 := N) b ⊆ B := hf rfl
  rw [supp_name] at hb
  have hb' := hb (Finset.mem_singleton_self b)
  have hdw : Disjoint B (supp (𝔸 := N) w) := hd.mono_right Finset.subset_union_right
  have hdv : Disjoint B (supp (𝔸 := N) v) :=
    hd.mono_right ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have hbw := Finset.disjoint_left.mp hdw hb'
  have hbv := Finset.disjoint_left.mp hdv hb'
  obtain ⟨_, hdom, rfl, _⟩ := of_join_single (join_comm hj)
  refine (Res.mk_congr ?_).trans (alloc_outcome_eq v w hbw hbv hl hv)
  rw [supp_prod, supp_name, Heap.supp_set_fresh hdom]
  intro a ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  exact ⟨fun h => by
    have := Finset.disjoint_left.mp hdw h
    have := Finset.disjoint_left.mp hdv h
    tauto, fun h => h ▸ hb'⟩

end SSA.HeapTypicality.Proofs

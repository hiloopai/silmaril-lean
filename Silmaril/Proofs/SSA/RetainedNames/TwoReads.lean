module

public import Silmaril.SSA.RetainedNames.TwoReads.Defs

/-! # Reacquiring a hidden pointer, even from an empty initial known set -/

public section

namespace Silmaril.SSA.RetainedNames.TwoReads.Proofs

open _root_.SSA Nom SepAlg Machine GhostHeap LockNames

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem list_support (l : 𝔸) : supp (𝔸 := 𝔸) (listFam l) = {l} := by
  apply Finset.Subset.antisymm (supp_listFam_subset l)
  rw [Finset.singleton_subset_iff]
  by_contra hn
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({l} : Finset 𝔸)
  have ne : a ≠ l := by simpa using ha
  have e : FinPerm.swap l a • listFam l = listFam l :=
    smul_eq_of_fixes_supp fun x hx => (hn (Finset.mem_singleton.1
      (supp_listFam_subset l hx) ▸ hx)).elim
  rw [smul_listFam, FinPerm.swap_apply_left] at e
  have hm : cell2 l a ∈ (listFam l).sat () := ⟨a, ne, rfl⟩
  rw [← e] at hm
  obtain ⟨b, _, eq⟩ := hm
  have hv := cell2_val a b
  rw [← eq, cell2, Heap.set_val, ite_eq_right ne, Heap.single_val, ite_eq_left rfl] at hv
  cases hv

omit [Infinite 𝔸] in
theorem thread_support (l : 𝔸) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (thread l) := by
  apply supports_twice
  · exact fun π hπ => ActSig.Act.ext rfl (heq_of_eq (supports_listFam l (by simp) π hπ))
  · exact fun π hπ => ActSig.Act.ext rfl (heq_of_eq (supports_listFam l (by simp) π hπ))
  · exact fun _ hπ => ActSig.Act.ext rfl (heq_of_eq (hπ l (by simp)))
  · exact fun π _ => ActSig.Act.ext rfl (heq_of_eq (smul_botFam π))

private theorem read_step {l a : 𝔸} {K D : Finset 𝔸}
    {κ : (Sig 𝔸).R (read l) → Tree (Sig 𝔸).R Unit}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (read l) κ)) :
    (reading 𝔸).Step (Tree.node (read l) κ) (cell2 l a, Kn.some K) ∅ (κ (Val.name a))
      (cell2 l a, Kn.some K) := by
  let O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸)) := {Res.mk ∅ (Val.name a, cell2 l a)}
  have he : (HM 𝔸).step (readA l) (cell2 l a) = some O := step_readT l a
  have hmem : Res.mk ∅ (Val.name a, (cell2 l a, Kn.some K)) ∈ keepSet O (Kn.some K) :=
    ⟨∅, Val.name a, cell2 l a, rfl, Finset.disjoint_empty_left _, rfl⟩
  refine step_node_empty hs ?_ hmem
  change ((HM 𝔸).step (readA l) (cell2 l a)).map _ = _
  rw [he]
  rfl

private theorem visit {l a : 𝔸} (ha : a ≠ l) {D K H B : Finset 𝔸}
    (f : (Sig 𝔸).R (read l) → Tree (Sig 𝔸).R Unit)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (acquire l) fun _ =>
      Tree.node (read l) fun v => Tree.node (release l) fun _ => f v))
    (hp : Disjoint (D \ (K ∪ supp (listFam l))) (supp (cell2 l a)))
    (hb : supp (cell2 l a) \ (K ∪ supp (listFam l)) = B) (hf : Disjoint B H) :
    (reading 𝔸).ReachesD H (Tree.node (acquire l) fun _ =>
      Tree.node (read l) fun v => Tree.node (release l) fun _ => f v)
      (emp, Kn.some K) B (f (Val.name a)) (emp, Kn.some (K ∪ supp (cell2 l a))) := by
  let r := cell2 l a
  let K' := K ∪ supp r
  have hr : r ∈ (context l).guard () := ⟨a, ha, rfl⟩
  have hs₁ := Tree.supports_node_sub hs ()
  have hs₂ := Tree.supports_node_sub hs₁ (Val.name a)
  have h₁ := take_step (K := K) (HM 𝔸) (context l) () _ hs
    (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _) hp hr (join_comm (join_emp r))
  have h₂ := read_step (K := K') (a := a) hs₁
  have h₃ := give_step (K := K') (HM 𝔸) (context l) () _ hs₂ hr (join_comm (join_emp r))
  change (reading 𝔸).Step _ _ (supp (cell2 l a) \ (K ∪ supp (listFam l))) _ _ at h₁
  rw [hb] at h₁
  have he : K' ∪ supp r = K' := Finset.union_eq_left.2 Finset.subset_union_right
  rw [he] at h₃
  have steps := ReachesD.step h₁ hf (ReachesD.step h₂ (Finset.disjoint_empty_left _)
    (ReachesD.step h₃ (Finset.disjoint_empty_left _) (ReachesD.refl _ _ _)))
  simp only [Finset.union_empty] at steps
  exact steps

theorem after_release {l a : 𝔸} (ha : a ≠ l) (K : Finset 𝔸) :
    (reading 𝔸).ReachesD ∅ (thread l) (emp, Kn.some K)
      (supp (cell2 l a) \ (K ∪ {l})) (rest l a) (emp, Kn.some (K ∪ supp (cell2 l a))) := by
  refine visit ha (twiceRest (acquire l) (release l) (read l) fail) (thread_support l)
    ?_ ?_ (Finset.disjoint_empty_right _)
  · rw [list_support, Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_right]
    exact Finset.disjoint_empty_left _
  · rw [list_support]

theorem retained {l a : 𝔸} (ha : a ≠ l) {D : Finset 𝔸}
    (hd : Supports (↑D : Set 𝔸) (rest l a)) : a ∈ D := by
  by_contra hn
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a (insert l D))
  simp only [Finset.mem_insert, not_or] at hb
  let π := FinPerm.swap a b
  have hπ : π • rest l a = rest l a := hd π fun x hx =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hn (e ▸ hx)) (fun e => hb.2.2 (e ▸ hx))
  have hl : π l = l := FinPerm.swap_apply_of_ne_of_ne ha.symm (Ne.symm hb.2.1)
  have hg : π • listFam l = listFam l := by rw [smul_listFam, hl]
  have hh := smul_twiceRest (S := Sig 𝔸) π (acq := acquire l) (rel := release l)
    (rd := read l) (flt := fail) (ActSig.Act.ext rfl (heq_of_eq hg))
    (ActSig.Act.ext rfl (heq_of_eq hg)) (ActSig.Act.ext rfl (heq_of_eq hl))
    (ActSig.Act.ext rfl (heq_of_eq (smul_botFam π))) (Val.name a)
  have he := twiceRest_injective (acq := acquire l) (rel := release l) () () (hh.symm.trans hπ)
  have eq : Val.name (π a) = Val.name a := he
  exact hb.1 ((FinPerm.swap_apply_left a b).symm.trans (Val.name.inj eq))

theorem local_faults {l a : 𝔸} (ha : a ≠ l) (K : Finset 𝔸) :
    (reading 𝔸).Faults (thread l) (emp, Kn.some K) := by
  let r := cell2 l a
  let K' := K ∪ supp r
  have h₁ := after_release ha K
  have hs₁ := Tree.supports_node_sub (thread_support l) ()
  have hs₂ := Tree.supports_node_sub hs₁ (Val.name a)
  have hs₃ := Tree.supports_node_sub hs₂ ()
  have sub : supp r ⊆ K' ∪ supp (listFam l) :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have h₂ := visit (K := K') (H := ∅ ∪ (supp r \ (K ∪ {l}))) ha
    (twiceEnd fail (Val.name a)) hs₃
    (Finset.disjoint_left.2 fun _ hx hr => (Finset.mem_sdiff.1 hx).2 (sub hr))
    (Finset.sdiff_eq_empty_iff_subset.2 sub) (Finset.disjoint_empty_left _)
  have h := (h₁.trans h₂).reaches
  refine ⟨_, _, fail, _, h, twiceEnd_self _ _, ?_⟩
  change ((HM 𝔸).step faultA emp).map _ = none
  rw [step_faultA]
  rfl

theorem shared_faults (l a : 𝔸) :
    (shared (HM 𝔸) (context l)).Faults (thread l) (cell2 l a, Free.some {()}) := by
  exact (locks (HM 𝔸) (context l)).twice_faults (thread_support l) (i := ())
    (bA := ()) (bR := ()) (v := Val.name a) rfl rfl rfl rfl rfl rfl
    (step_readT l a) rfl (step_faultA _) (Finset.mem_singleton_self ())

open scoped Pointwise

theorem two_roundTrips (l : 𝔸) :
    let L := context l
    let c := roundTrip (GS 𝔸) L ()
    let σ := scheduler L (heapSched.ghost (fun _ : Unit => Unit))
    let Q := restored L () {emp}
    (shared (HM 𝔸) L).Triple (σ.inter c c)
      (star (up Unit (star {emp} {emp})) (LockInv (locks (HM 𝔸) L)))
      (starPost (upPost Unit (parPost 𝔸 Q Q)) (LockInv (locks (HM 𝔸) L))) := by
  let L := context l
  have he : (HM 𝔸).Equivariant := withGhost_equivariant heap_equivariant
  have hi : (HM 𝔸).NoInvent := withGhost_noInvent heap_noInvent Heap.w1
  have hf : ∀ i, Supports (↑({l} : Finset 𝔸) : Set 𝔸) (L.family i) :=
    fun _ => supports_listFam l (by simp)
  have ht := roundTrip_triple L () he Heap.w1 (listFam_determinate l) supports_emp
  have hc := roundTrip_support (S := GS 𝔸) L ()
  have ha := roundTrip_acts (M := HM 𝔸) L ()
  have hq := restored_support L () supports_emp
  exact inter_triple_supported _ he hi Heap.w1 hf ha ha hc hc ht ht hq hq

end Silmaril.SSA.RetainedNames.TwoReads.Proofs

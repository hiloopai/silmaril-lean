module

public import Silmaril.Proofs.SSA.AtomicVisibility.Base

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/WorldStep.lean`
(59941fd8). Adapt his construction of the successor: the existential
conclusions of the imported step lemmas hide the chosen parts. Use the
same joins to establish transport **before** hiding the witnesses.
-/

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped Pointwise ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {MC : Machine A (S.withView A) (CMem A Fam)}
  {MB : Beside M MC} {E : XFam A S (CMem A Fam) Fml} {Wx : WExt MB E}

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D : Finset A} {g z : APart A Fam Fml} {σ : St A S X}
  {vs : Views A} {m m' : Mem A} {d : WData A S (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml}

theorem step_fork (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A}
    {κ' : (thrSig A S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig A S).R X} {a : A}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ')) (ha : a ∉ D) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' (Sum.inl a))).addThr a (κ' (Sum.inr PUnit.unit)))
      (vs.setView (Sum.inl a) (vs.view i)) m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, -, rfl⟩ := h.node ht
  obtain ⟨P, Qf⟩ : Fml × Fml := v₁
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨-, pc, pp, hpc, hjp, hch⟩ := (hs.unfold.old xOld_of_thr).fork P Qf κ rfl
  obtain ⟨hchild, hpar⟩ := hch a ha
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have haz : a ∉ z.2.1.dom := fun h' =>
    ha (h.zD (supp_hdls_subset z (FMap.dom_subset_supp _ h')))
  have hzh := join_hdl_of_not_mem (W := (CMem A Fam)) Qf haz
  obtain ⟨E', hE1, hE2⟩ := join_assoc (join_comm hjp) hj
  obtain ⟨pp', hp1, hp2⟩ := join_xchg hE2 hzh
  have hat : a ∉ σ.thr.dom := fun h' => ha (h.thrD h')
  have hia : i ≠ Sum.inl a := fun e => hat (St.inl_mem_threads.1 (e ▸ hi))
  have hsQ : supp (𝔸 := A) Qf ⊆ D := by
    have h1 := supp_act_of_supports hs.supports
    have h2 : supp (𝔸 := A) ((P, Qf) : Fml × Fml) ⊆ D := h1
    rw [supp_prod] at h2
    exact Finset.subset_union_right.trans h2
  have hDD : D ⊆ insert a D := Finset.subset_insert a D
  have hpar' := hpar pp' hp1
  refine ⟨insert a D,
    { d with
      ct := Function.update (Function.update d.ct i (κ (Sum.inl a))) (Sum.inl a)
        (κ (Sum.inr PUnit.unit))
      pt := Function.update (Function.update d.pt i pp') (Sum.inl a) pc
      qf := Function.update d.qf a Qf },
    (z.1, z.2.1.insert a ⟨Qf⟩, z.2.2), r, hDD, ?_, valid,
    fun _ _ _ => rfl, Accounting.Proofs.fork hi (fun h => hat (St.inl_mem_threads.1 h)) ha hjp hp1, .keep ?_⟩
  swap
  · intro l U b
    simp only [PoolBears, St.threads_addThr, St.threads_setTree, St.lk_addThr, St.lk_setTree,
      Views.lock_setView]
    rcases b with ⟨j, hj, s, le⟩ | b
    · have hja : j ≠ Sum.inl a := fun eq => hat (St.inl_mem_threads.1 (eq ▸ hj))
      by_cases eq : j = i
      · subst j
        rcases (share_join hjp l).1 s with s | s
        · refine .inl ⟨Sum.inl a, Finset.mem_insert_self .., ?_⟩
          rw [Function.update_self, Views.view_setView_self]
          exact ⟨s, le⟩
        · refine .inl ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
          rw [Function.update_of_ne hia, Function.update_self, Views.view_setView_of_ne _ hia]
          exact ⟨(share_join hp1 l).2 (.inl s), le⟩
      · refine .inl ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
        rw [Function.update_of_ne hja, Function.update_of_ne eq, Views.view_setView_of_ne _ hja]
        exact ⟨s, le⟩
    · exact .inr b
  have hpostS : ∀ j : Thr A, j ≠ Sum.inl a →
      WData.postS (S := S) (X := X)
        { d with
          ct := Function.update (Function.update d.ct i (κ (Sum.inl a))) (Sum.inl a)
            (κ (Sum.inr PUnit.unit))
          pt := Function.update (Function.update d.pt i pp') (Sum.inl a) pc
          qf := Function.update d.qf a Qf } semR Spm j = d.postS semR Spm j := by
    intro j hj
    cases j with
    | inl b =>
      show RAV.stopPost semR (Function.update d.qf a Qf b) = RAV.stopPost semR (d.qf b)
      rw [Function.update_of_ne fun e => hj (congrArg Sum.inl e)]
    | inr u => rfl
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ (Sum.inl a)))).addThr a
            (Tree.forget (κ (Sum.inr PUnit.unit)))) =
            insert (WSlot.thr (Sum.inl a)) (wslots σ) := by
          unfold wslots
          rw [St.threads_addThr, St.lk_addThr, St.threads_setTree, St.lk_setTree,
            Finset.image_insert]
          ext s
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
        rw [e1]
        change BigJoin (((d.setThr i (κ (Sum.inl a)) pp').setThr (Sum.inl a)
          (κ (Sum.inr PUnit.unit)) pc).part g) _ _
        rw [WData.part_setThr, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.thr (Sum.inl a) from
            fun e => hia (WSlot.thr.inj e))]
        exact BigJoin.add2 (thr_mem_wslots.2 hi)
          (fun h' => hat (St.inl_mem_threads.1 (thr_mem_wslots.1 h'))) hG hE1 hp2
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        by_cases ej : j = Sum.inl a
        · subst ej
          rw [St.tree_addThr_self _ a
            ⟨insert a D, Tree.forget_supports hchild.supports⟩] at hj
          obtain rfl := Option.some.inj hj
          dsimp only
          rw [Function.update_self]
        · rw [St.tree_addThr_of_ne ej] at hj
          dsimp only
          rw [Function.update_of_ne ej]
          exact h.tree_setTree hi hpar'.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_addThr, St.threads_setTree, Finset.mem_insert] at hj
        by_cases ej : j = Sum.inl a
        · subst ej
          rw [Views.view_setView_self]
          show RSafeX MC semR E (fun _ => ∅)
            (RAV.stopPost semR (Function.update d.qf a Qf a))
            (insert a D) (vs.view i) _ _
          dsimp only
          rw [Function.update_self, Function.update_self, Function.update_self]
          exact hchild
        · rw [hpostS j ej, Views.view_setView_of_ne _ ej]
          dsimp only
          rw [Function.update_of_ne ej, Function.update_of_ne ej]
          have := h.safe_setTree hQm hSpm hDD (V' := vs.view i) hpar' j (hj.resolve_left ej)
          by_cases ei : j = i
          · subst ei
            rwa [Views.view_setView_self] at this
          · rwa [Views.view_setView_of_ne _ ei] at this
      hdls := fun b => by
        show (z.2.1.insert a ⟨Qf⟩).val b = _
        by_cases eb : b = a
        · subst eb
          rw [FMap.val_insert_self, St.mode_addThr_self, ite_eq_left rfl]
          show _ = some (⟨Function.update d.qf b Qf b⟩ : Excl Fml)
          rw [Function.update_self]
        · rw [FMap.val_insert_of_ne _ eb, St.mode_addThr_of_ne eb, St.mode_setTree, h.hdls b]
          show _ = if _ then some (⟨Function.update d.qf a Qf b⟩ : Excl Fml) else none
          rw [Function.update_of_ne eb]
      cells := fun ℓ => by
        rw [St.lk_addThr, St.lk_setTree]
        exact h.cells ℓ
      free := fun ℓ hl => by
        rw [St.lk_addThr, St.lk_setTree] at hl
        rw [Views.lock_setView]
        exact h.free ℓ hl
      held := fun ℓ hl => by
        rw [St.lk_addThr, St.lk_setTree] at hl
        exact h.held ℓ hl
      thrD := by
        rw [St.thr_dom_addThr, St.thr_dom_setTree]
        exact Finset.insert_subset_insert a h.thrD
      zD := by
        rw [part_W1 hW1 _ _ _ hzh, supp_hdl]
        exact Finset.union_subset (h.zD.trans hDD) (Finset.insert_subset_insert a hsQ)
      vD := by
        refine (Views.supp_setView_subset vs (Sum.inl a) (vs.view i)).trans ?_
        rw [supp_inl, supp_name]
        exact Finset.union_subset (Finset.union_subset (h.vD.trans hDD)
          (((Views.supp_view_subset vs i).trans h.vD).trans hDD))
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)) }

theorem step_join (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A} {a : A}
    {κ' : (thrSig A S).R ⟨.inr .join, a⟩ → Tree (thrSig A S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ')) (hr : σ.JoinReady a) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' PUnit.unit)).dropThr a)
      ((vs.setView i (vs.view i ⊔ vs.view (Sum.inl a))).dropThr a) m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.node ht
  have hv' : a = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨Qf, p₀, hjp, hgo⟩ := (hs.unfold.old xOld_of_thr).join a κ rfl
  obtain ⟨t, hta, hend⟩ := hr
  have hat : Sum.inl a ∈ σ.threads := St.inl_mem_threads.2 (FMap.mem_dom_of_eq_some hta)
  have htree : σ.tree (Sum.inl a) = some t.1 := by rw [St.tree_inl, hta]; rfl
  have hia : i ≠ Sum.inl a := by
    rintro rfl
    rw [htree] at ht
    have e := Option.some.inj ht
    rcases hend with ⟨x, hx⟩ | ⟨κs, hκ⟩
    · exact Tree.ret_ne_node _ _ _ (hx.symm.trans e)
    · have := Tree.node_act_inj (hκ.symm.trans e)
      cases this
  have hpa := h.of_ended htree hend
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (thr_mem_wslots.2 hat)
    (fun e => hia (WSlot.thr.inj e)) h.prod
  have hzh : z.2.1.val a = some ⟨Qf⟩ := hdl_sub (Sub.trans ⟨p₀, hjp⟩ ⟨E, join_comm hjE⟩)
  obtain ⟨-, hqf⟩ := h.of_hdl hzh
  rw [hqf] at hpa
  obtain ⟨w, hw1, hw2⟩ := join_assoc (join_comm hjp) hjE
  obtain rfl : w = _ := join_cancel (join_comm hw2) (join_hdl_erase hzh)
  obtain ⟨p', hp1, hp2⟩ := join_assoc' hw1 hje
  have hsafe := hgo _ _ hpa p' hp1
  have hD : D ⊆ D ∪ supp (d.pt (Sum.inl a)) ∪ supp (vs.view (Sum.inl a)) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, d.setThr i (κ PUnit.unit) p', (z.1, z.2.1.erase a, z.2.2), r, hD, ?_, valid,
    fun _ _ _ => rfl, Accounting.Proofs.joinThread hi hat hia ⟨_, join_comm hjp⟩ hp1, .keep ?_⟩
  swap
  · intro l U b
    simp only [PoolBears, WData.setThr, St.threads_dropThr, St.threads_setTree, St.lk_dropThr,
      St.lk_setTree, Views.lock_dropThr, Views.lock_setView]
    rcases b with ⟨j, hj, s, le⟩ | b
    · by_cases ej : j = Sum.inl a
      · subst j
        refine .inl ⟨i, Finset.mem_erase.2 ⟨hia, hi⟩, ?_⟩
        rw [Function.update_self, Views.view_dropThr_of_ne _ hia, Views.view_setView_self]
        exact ⟨(share_join hp1 l).2 (.inr s), le.trans (RA.View.le_sup_right _ _)⟩
      · refine .inl ⟨j, Finset.mem_erase.2 ⟨ej, hj⟩, ?_⟩
        rw [Views.view_dropThr_of_ne _ ej]
        by_cases eq : j = i
        · subst j
          rw [Function.update_self, Views.view_setView_self]
          have sp := ((share_join hjp l).1 s).resolve_right (fun ne => ne rfl)
          exact ⟨(share_join hp1 l).2 (.inl sp), le.trans (RA.View.le_sup_left _ _)⟩
        · rw [Function.update_of_ne eq, Views.view_setView_of_ne _ eq]
          exact ⟨s, le⟩
    · exact .inr b
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).dropThr a) =
            (wslots σ).erase (WSlot.thr (Sum.inl a)) := by
          unfold wslots
          rw [St.threads_dropThr, St.lk_dropThr, St.threads_setTree, St.lk_setTree]
          ext s
          cases s <;> simp
        rw [e1, WData.part_setThr]
        have := BigJoin.del2 (d.part g (.thr (Sum.inl a))) (thr_mem_wslots.2 hi)
          (fun e => hia (WSlot.thr.inj e)) he hp2
        rwa [Function.update_eq_self] at this
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        by_cases ej : j = Sum.inl a
        · subst ej
          rw [St.tree_dropThr_self] at hj
          cases hj
        · rw [St.tree_dropThr_of_ne ej] at hj
          exact h.tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_dropThr, St.threads_setTree, Finset.mem_erase] at hj
        rw [Views.view_dropThr_of_ne _ hj.1]
        exact h.safe_thr hQm hSpm hD hsafe (Views.view_setView_self _ _ _) j
          (fun e => Views.view_setView_of_ne _ e _) hj.2
      hdls := fun b => by
        show (z.2.1.erase a).val b = _
        by_cases eb : b = a
        · subst eb
          rw [FMap.val_erase_self, St.mode_dropThr_self, ite_eq_right (by simp)]
        · rw [FMap.val_erase_of_ne _ eb, St.mode_dropThr_of_ne eb, St.mode_setTree]
          exact h.hdls b
      cells := fun ℓ => by
        rw [St.lk_dropThr, St.lk_setTree]
        exact h.cells ℓ
      free := fun ℓ hl => by
        rw [St.lk_dropThr, St.lk_setTree] at hl
        rw [Views.lock_dropThr, Views.lock_setView]
        exact h.free ℓ hl
      held := fun ℓ hl => by
        rw [St.lk_dropThr, St.lk_setTree] at hl
        exact h.held ℓ hl
      thrD := by
        rw [St.thr_dom_dropThr, St.thr_dom_setTree]
        exact (Finset.erase_subset _ _).trans (h.thrD.trans hD)
      zD := by
        have := part_W1 hW1 _ _ _ (join_hdl_erase (W := (CMem A Fam)) hzh)
        exact (Finset.subset_union_left.trans (le_of_eq this.symm)).trans (h.zD.trans hD)
      vD := ((Views.supp_dropThr_subset _ _).trans (Views.supp_setView_subset vs i _)).trans
        (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hsafe.supp_view)
          ((h.supp_thr hi).trans hD)) }

theorem step_detach (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A} {a : A}
    {κ' : (thrSig A S).R ⟨.inr .detach, a⟩ → Tree (thrSig A S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ')) (hr : σ.Joinable a) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' PUnit.unit)).detach a) vs m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.node ht
  have hv' : a = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨Qf, p₀, hjp, -, hsafe⟩ := (hs.unfold.old xOld_of_thr).detach a κ rfl
  obtain ⟨t, hta⟩ := hr
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have hzh : z.2.1.val a = some ⟨Qf⟩ := hdl_sub (Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩)
  obtain ⟨w, hw1, hw2⟩ := join_assoc (join_comm hjp) hj
  obtain rfl : w = _ := join_cancel (join_comm hw2) (join_hdl_erase hzh)
  refine ⟨D, d.setThr i (κ PUnit.unit) p₀, (z.1, z.2.1.erase a, z.2.2), r, subset_rfl, ?_, valid,
    fun _ _ _ => rfl, Accounting.Proofs.detach ⟨_, join_comm hjp⟩, .keep ?_⟩
  swap
  · intro l U b
    simp only [PoolBears, WData.setThr, St.threads_detach, St.threads_setTree, St.lk_detach,
      St.lk_setTree]
    rcases b with ⟨j, hj, s, le⟩ | b
    · refine .inl ⟨j, hj, ?_⟩
      by_cases eq : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨((share_join hjp l).1 s).resolve_right (fun ne => ne rfl), le⟩
      · rw [Function.update_of_ne eq]
        exact ⟨s, le⟩
    · exact .inr b
  exact
    { prod := by
        rw [wslots_congr ((St.threads_detach _ _).trans (St.threads_setTree σ i _))
          ((St.lk_detach _ _).trans (St.lk_setTree σ i _)), WData.part_setThr]
        exact BigJoin.replace (thr_mem_wslots.2 hi) hG hw1
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_detach] at hj
        exact h.tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_detach, St.threads_setTree] at hj
        exact h.safe_thr hQm hSpm subset_rfl hsafe rfl j (fun _ => rfl) hj
      hdls := fun b => by
        show (z.2.1.erase a).val b = _
        by_cases eb : b = a
        · subst eb
          rw [FMap.val_erase_self, St.mode_detach_self
            (by rw [St.thr_dom_setTree]; exact FMap.mem_dom_of_eq_some hta), ite_eq_right (by simp)]
        · rw [FMap.val_erase_of_ne _ eb, St.mode_detach_of_ne eb, St.mode_setTree]
          exact h.hdls b
      cells := fun ℓ => by
        rw [St.lk_detach, St.lk_setTree]
        exact h.cells ℓ
      free := fun ℓ hl => by
        rw [St.lk_detach, St.lk_setTree] at hl
        exact h.free ℓ hl
      held := fun ℓ hl => by
        rw [St.lk_detach, St.lk_setTree] at hl
        exact h.held ℓ hl
      thrD := by
        rw [St.thr_dom_detach, St.thr_dom_setTree]
        exact h.thrD
      zD := by
        have := part_W1 hW1 _ _ _ (join_hdl_erase (W := (CMem A Fam)) hzh)
        exact (Finset.subset_union_left.trans (le_of_eq this.symm)).trans h.zD
      vD := h.vD }

end SSA.AtomicVisibility.Proofs

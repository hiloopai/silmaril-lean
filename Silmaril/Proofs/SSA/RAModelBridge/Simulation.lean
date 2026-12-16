module

public import Silmaril.Proofs.SSA.RAModelBridge.Visibility

public section

/-!
The simulation below extends Neel Krishnaswami's `Pool.Rel.forward`
(`lean/SSA/Thread/PoolClosed4.lean`). It follows the same scheduler and
annotated pool, and maintains RA visibility and a bound on fresh names.
-/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg Pool
open scoped Pointwise ProdAlg
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
variable {s s' : Parts A X} {m m' : Memory A} {root t : A} {D D' K B N : Finset A}
variable {u u' : Scheduler A X} {w w' : Heap A} {g : Part A (Heap A) (Std.Fml A)}

private theorem result_names {a : (Sig A).Act} {b : (Sig A).Ret a.kind}
    (hs : (Std.model A).Mt.ActStep a w B b w') (ha : supp a ⊆ K) (hw : supp w ⊆ K) :
    supp (b, w') ⊆ K ∪ B := by
  obtain ⟨O, hst, ho, _⟩ := hs
  have h := Std.mt_noInvent a w O hst _ ho
  rw [Res.supp_mk] at h
  intro x hx
  by_cases he : x ∈ B
  · exact Finset.mem_union_right _ he
  · exact Finset.mem_union_left _ (Finset.union_subset ha hw (h (Finset.mem_sdiff.mpr ⟨hx, he⟩)))

private theorem heap_names (h : (Std.model A).Mt.PoolStep u w B u' w')
    (hs : Supports (↑K : Set A) u) (hw : supp w ⊆ K) : supp w' ⊆ K ∪ B := by
  cases h with
  | @base i k v κ _ _ _ b ht ha _ =>
    have hv : supp (⟨k, v⟩ : (Sig A).Act) ⊆ K := by
      rw [ActSig.supp_act]
      exact supp_subset (Tree.supports_node_arg (S := thrSig A (Sig A)) (k := .inl k)
        (St.supports_tree hs ht))
    have h := result_names ha hv hw
    rw [supp_prod] at h
    exact Finset.union_subset_right h
  | _ => exact hw.trans Finset.subset_union_left

private theorem learned_names (h : Pool.Step (Std.model A).Mt (Std.thr A).sem s g t B N s')
    (hs : Supports (↑K : Set A) s) (hw : supp w ⊆ K)
    {τ : Tok A (Std.Fml A)} (hf : FitsAt (Std.thr A).sem s g (w, τ)) : N ⊆ K ∪ B := by
  cases h with
  | @base k v κ p e z B b w' h' ht he hj ha hj' =>
    have hv : supp (⟨k, v⟩ : (Sig A).Act) ⊆ K := by
      rw [ActSig.supp_act]
      exact supp_subset (Tree.supports_node_arg (S := thrSigF A (Std.Fml A) (Sig A)) (k := .inl k)
        (Cfg.supports_thr hs ht).2.1)
    obtain rfl := (fitsAt_base hf ht he hj hj' (κ b)).1
    exact Finset.union_subset (hw.trans Finset.subset_union_left) (result_names ha hv hw)
  | join _ h | acquire _ h | destroy _ h =>
    exact (h.given_subset (Cfg.supports_tbl hs)).trans Finset.subset_union_left
  | fork | newlock => exact Finset.subset_union_right
  | _ => exact Finset.empty_subset _

private theorem reserve (hr : Rel (Std.model A).Mt (Std.thr A).sem root g D u w s)
    (hD : D ⊆ K) (hs : Supports (↑K : Set A) s) (hw : supp w ⊆ K)
    (h : GStep (Std.model A).Mt (Std.thr A).sem g D s B D' s') :
    D' ⊆ K ∪ B ∧ Supports (↑(K ∪ B) : Set A) s' := by
  cases h with
  | mk hf hst _ =>
    obtain ⟨_, rfl⟩ := hr.whole_eq hf
    have hN := learned_names hst hs hw hf
    exact ⟨Finset.union_subset (Finset.union_subset (hD.trans Finset.subset_union_left) hN)
      (hw.trans Finset.subset_union_left),
      (hst.supports Heap.w1 hs).mono (Finset.coe_subset.mpr (Finset.union_subset Finset.subset_union_left hN))⟩

-- A join may find its child still at stop in the annotated pool.
private theorem stop_child {a : A} (hr : Rel (Std.model A).Mt (Std.thr A).sem root g D u m.heap s)
    (hv : Visible m s g) (hD : D ⊆ K) (hs : Supports (↑K : Set A) s) (hw : supp m.heap ⊆ K)
    (hj : u.JoinReady a) :
    ∃ D' s', Rel (Std.model A).Mt (Std.thr A).sem root g D' u m.heap s' ∧
      Visible m s' g ∧ D' ⊆ K ∧ Supports (↑K : Set A) s' ∧ a ∉ s'.pool.dom := by
  by_cases hap : a ∈ s.pool.dom
  swap
  · exact ⟨D, s, hr, hv, hD, hs, hap⟩
  obtain ⟨hm, tr, hta, hend⟩ := St.joinReady_iff.mp hj
  obtain ⟨⟨ca, pa⟩, hca⟩ := FMap.mem_dom_iff.mp hap
  have hc := hr.corr
  obtain ⟨j, hh, he, htj⟩ := hc.of_pool hca
  obtain rfl : j = Sum.inl a := hc.tid_inj hh (St.mem_threads.mpr ⟨_, hta⟩) he
  rw [hta] at htj
  obtain rfl := Option.some.inj htj
  have safe := hr.safe _ _ _ hca
  rcases hend with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have e : a = root := safe.unfold.ret x rfl
    exact (hc.fresh (e ▸ St.inl_mem_threads.mp hh)).elim
  obtain ⟨v, κ, rfl, _, _⟩ := Tree.forget_eq_node hκ
  obtain ⟨Q, htok, hp⟩ : ∃ Q, s.tok.val a = some Q ∧ pa ∈ (Std.thr A).sem Q :=
    safe.unfold.stop κ rfl
  obtain ⟨⟨Q', e⟩, hth⟩ := FMap.mem_dom_iff.mp ((hc.th a).mp hm)
  obtain rfl : e = .running := (hc.run _ _ _ hth).mpr hap
  obtain ⟨τ, hF⟩ := hr.whole
  obtain rfl : Q' = Q := by
    have h := hF.agree.runs a Q' hth
    rw [Cfg.tok_whole hF.prod htok] at h
    exact (congrArg Excl.val (Option.some.inj h)).symm
  have hao := Finset.disjoint_left.mp hF.out hap
  have hst := can_stop (M := (Std.model A).Mt) (g := g) hca htok hth hp
  obtain ⟨D', h1, h2⟩ := hr.gstep' hF hst (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (not_base_node hca)
    fun _ => ((hc.mono3 _ _).stop hca hao hth pa).of_eq rfl rfl rfl
  have hres := reserve hr hD hs hw h1
  rw [Finset.union_empty] at hres
  exact ⟨D', _, h2, sync_visible hv hst hca rfl, hres.1, hres.2, by
    change a ∉ (s.pool.erase a).dom
    rw [FMap.dom_erase]; exact Finset.notMem_erase _ _⟩

theorem move_certified (h : Certified root ⟨u, m, K⟩) (hs : Move root u m B u' m')
    (hnew : Disjoint B K) : Certified root ⟨u', m', K ∪ B⟩ := by
  have hcur := certified_current h
  have hproj := move_project h.1 hcur hs
  refine ⟨move_wf h.1 hs, ?_⟩
  obtain ⟨hwf, σ, g, D, hR, hV, hD, hσ, hw⟩ := h
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hd := hnew.mono_right hD
  have hdw := hproj.disjoint_w
  have hheap := heap_names hproj (hc.supports.mono (Finset.coe_subset.mpr hD)) hw
  cases hs with
  | @base i k v κ _ _ _ b htr hacc _ =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.mpr ⟨_, htr⟩
    have hact := access_project hwf (fun x => hcur _ _ _ _ x htr) hacc
    have safe := (hR.safe _ _ _ hp).unfold.base k v κ' rfl
    have own := fun x => target_owned (x := x) (safe emp p.1 (join_emp _)).1
    obtain ⟨E, hE, hj⟩ := hF.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp))
    rw [Cfg.part_thr_of hp] at hj
    obtain ⟨h', hj', _⟩ := (safe E.1 m.heap hj.1).2 B b m'.heap hact hd
    have hst := Pool.Step.base (sem := (Std.thr A).sem) hp hE hj hact hj'
    have hf' := (fitsAt_base hF hp hE hj hj' (κ' b)).2
    obtain ⟨D', h1, h2⟩ := hR.gstep hF hst hd hdw ⟨τ, hf'⟩ fun hsup =>
      (hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, access_visible hV hF hp own hj.1 hj' hacc, hres.1, hres.2, hheap⟩
  | @fork i κ _ a htr ha haw =>
    obtain ⟨v₁, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain ⟨P, Qf⟩ := v₁
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hap : a ∉ σ.pool.dom := fun h => haD (hc.pool_sub h)
    have hao : a ∉ σ.out.dom := fun h => haD (hc.out_sub h)
    have hath : σ.th.val a = none := FMap.not_mem_dom_iff.1 fun h => haD (hc.th_sub h)
    have hta : tid root i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hp)
    obtain ⟨pc, pp', hst⟩ := can_fork (a := a) hF hp (hR.safe _ _ _ hp) hap hao hath
      (fun h => haD (hR.runs τ hF h))
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).fork hi hp (by simp) (fun h => haD (hc.thrD h))
        (fun e => haD (by rw [e]; exact hc.main)) hap _ _ _ _ _
        (hsup _ _ _ (FMap.val_insert_self _ _ _))
        (hsup a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).of_eq rfl rfl rfl
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, sync_visible hV hst hp (by simp [Sync]), hres.1, hres.2, hheap⟩
  | @join i a κ _ htr hjr =>
    obtain ⟨hm, _, _, _⟩ := St.joinReady_iff.1 hjr
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨D₁, σ₁, hR₁, hV₁, hD₁, hσ₁, hap⟩ := stop_child hR hV hD hσ hw hjr
    have hc₁ := hR₁.corr
    obtain ⟨τ₁, hF₁⟩ := hR₁.whole
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc₁.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 ((hc₁.th a).1 hm)
    cases e with
    | running => exact (hap ((hc₁.run a Qa _ hth).1 rfl)).elim
    | stopped pq =>
      obtain ⟨p', hst⟩ := can_join hF₁ hp (hR₁.safe _ _ _ hp) hth
      obtain ⟨D', h1, h2⟩ := hR₁.gstep' hF₁ hst (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (not_base_node hp) fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
      have hres := reserve hR₁ hD₁ hσ₁ hw h1
      exact ⟨_, g, D', h2, sync_visible hV₁ hst hp rfl, hres.1, hres.2, hheap⟩
  | @detach i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 hath
    obtain ⟨p', hst⟩ := can_detach hF hp (hR.safe _ _ _ hp) hth
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, sync_visible hV hst hp rfl, hres.1, hres.2, hheap⟩
  | @newlock i κ _ ℓ htr hl hlw =>
    obtain ⟨R, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p', hst⟩ := can_newlock (ℓ := ℓ) hF hp (hR.safe _ _ _ hp) (hc.lk_none hlD)
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, sync_visible hV hst hp (by simp [Sync]), hres.1, hres.2, hheap⟩
  | @acquire i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p', hst⟩ := can_acquire hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R .held
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, sync_visible hV hst hp rfl, hres.1, hres.2, hheap⟩
  | @release i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, hlk⟩ := hc.lk_held hl
    obtain ⟨r, p', hst⟩ := can_release hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R (.free r)
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, sync_visible hV hst hp rfl, hres.1, hres.2, hheap⟩
  | @destroy i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p', hst⟩ := can_destroy hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ
    have hres := reserve hR hD hσ hw h1
    exact ⟨_, g, D', h2, sync_visible hV hst hp rfl, hres.1, hres.2, hheap⟩

end
end SSA.RAModelBridge.Proofs

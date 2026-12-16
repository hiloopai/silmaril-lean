module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Route

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Names

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
open _root_.SSA Nom SepAlg Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RaceUB
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal Nat X] {s s' : Parts Nat X} {g : Piece} {o : Rights}
  {root : Nat} {q q' : Site X} {w w' : Heap Nat} {D B : Finset Nat} {m m' : Mem}

/- The stop/join argument and correspondence of table updates adapt
Krishnaswami's PoolClosed4 and Silmaril's RAModelBridge simulation. -/

variable {K : Finset Nat} {u : Scheduler Nat X}

-- Nat join may find its child still at stop in the annotated pool.
private theorem stop_child {a : Nat} (hr : Rel (Std.model Nat).Mt (Std.thr Nat).sem root g D u w s)
    (hv : Accounts s g o) (hD : D ⊆ K) (hs : Supports (↑K : Set Nat) s) (hw : supp w ⊆ K)
    (hj : u.JoinReady a) :
    ∃ D' s', Rel (Std.model Nat).Mt (Std.thr Nat).sem root g D' u w s' ∧
      Accounts s' g o ∧ D' ⊆ K ∧ Supports (↑K : Set Nat) s' ∧ a ∉ s'.pool.dom := by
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
  · obtain rfl := SSA.Tree.forget_eq_ret hx
    have e : a = root := safe.unfold.ret x rfl
    exact (hc.fresh (e ▸ St.inl_mem_threads.mp hh)).elim
  obtain ⟨v, κ, rfl, _, _⟩ := SSA.Tree.forget_eq_node hκ
  obtain ⟨Q, htok, hp⟩ : ∃ Q, s.tok.val a = some Q ∧ pa ∈ (Std.thr Nat).sem Q :=
    safe.unfold.stop κ rfl
  obtain ⟨⟨Q', e⟩, hth⟩ := FMap.mem_dom_iff.mp ((hc.th a).mp hm)
  obtain rfl : e = .running := (hc.run _ _ _ hth).mpr hap
  obtain ⟨τ, hF⟩ := hr.whole
  obtain rfl : Q' = Q := by
    have h := hF.agree.runs a Q' hth
    rw [Cfg.tok_whole hF.prod htok] at h
    exact (congrArg Excl.val (Option.some.inj h)).symm
  have hao := Finset.disjoint_left.mp hF.out hap
  have hst := can_stop (M := (Std.model Nat).Mt) (g := g) hca htok hth hp
  obtain ⟨D', h1, h2⟩ := hr.gstep' hF hst (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (not_base_node hca)
    fun _ => ((hc.mono3 _ _).stop hca hao hth pa).of_eq rfl rfl rfl
  have hres := reserve hr hD hs hw h1
  rw [Finset.union_empty] at hres
  exact ⟨D', _, h2, stopped hv hca, hres.1, hres.2, by
    change a ∉ (s.pool.erase a).dom
    rw [FMap.dom_erase]; exact Finset.notMem_erase _ _⟩

theorem sync_at {t : Nat} {op : RaceUB.Sync Nat}
    (cut : At root q m o) (hs : MixedScheduler.Issue root q (.sync t op) q') :
    ∃ o', At root q' m o' ∧ Transfer o (.sync t op) o' := by
  obtain ⟨w, g, D, σ, eq, ⟨hR, hD, hσ, hw⟩, hV⟩ := cut
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  cases hs with
  | finish => exact ⟨o, ⟨w, g, D, σ, eq, ⟨hR, hD, hσ, hw⟩, hV⟩, fun _ => .inl rfl⟩
  | @fork i a κ htr _ fresh =>
    have hd : Disjoint {a} D := Finset.disjoint_singleton_left.mpr (fun h => fresh (hD h))
    have hdw : Disjoint {a} (supp w) := Finset.disjoint_singleton_left.mpr (fun h => fresh (hw h))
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
    obtain ⟨_, fit⟩ := h2.whole
    obtain ⟨o', acc, tr⟩ := route (op := .spawn a) hV hst hp (by simp [Matches]) fit
    exact ⟨o', ⟨w, g, D', _, eq, ⟨h2, hres.1, hres.2, hw.trans Finset.subset_union_left⟩, acc⟩, tr⟩
  | @join i a κ htr hjr =>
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
      rw [Finset.union_empty] at hres
      obtain ⟨_, fit⟩ := h2.whole
      obtain ⟨o', acc, tr⟩ := route (op := .join a) hV₁ hst hp rfl fit
      exact ⟨o', ⟨w, g, D', _, eq, ⟨h2, hres.1, hres.2, hw⟩, acc⟩, tr⟩
  | @acquire i ℓ κ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p', hst⟩ := can_acquire hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R .held
    have hres := reserve hR hD hσ hw h1
    rw [Finset.union_empty] at hres
    obtain ⟨_, fit⟩ := h2.whole
    obtain ⟨o', acc, tr⟩ := route (op := .acquire ℓ) hV hst hp rfl fit
    exact ⟨o', ⟨w, g, D', _, eq, ⟨h2, hres.1, hres.2, hw⟩, acc⟩, tr⟩
  | @release i ℓ κ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, hlk⟩ := hc.lk_held hl
    obtain ⟨r, p', hst⟩ := can_release hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.gstep' hF hst (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R (.free r)
    have hres := reserve hR hD hσ hw h1
    rw [Finset.union_empty] at hres
    obtain ⟨_, fit⟩ := h2.whole
    obtain ⟨o', acc, tr⟩ := route (op := .release ℓ) hV hst hp rfl fit
    exact ⟨o', ⟨w, g, D', _, eq, ⟨h2, hres.1, hres.2, hw⟩, acc⟩, tr⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs

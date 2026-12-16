module

public import Silmaril.SSA.Krishnaswami9BA.RA.Forward.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem GoodKept.proof_of_step {σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N F : Finset 𝔸}
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    GoodKept M sem g D σ (D ∪ N ∪ F) σ' := fun _ hm hG =>
  have h := hG.step hm hst hd
  ⟨h.fits, fun t c p ht =>
    (h.safe t c p ht).weaken Finset.subset_union_left (hm t) (fun _ _ _ _ hq => hq)⟩

theorem PoolKeeps.proof_refl : PoolKeeps M sem g t₀ D σ D σ :=
  ⟨fun _ _ h => h, fun h => h⟩

theorem PoolKeeps.proof_trans {D₁ D₂ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    (h : PoolKeeps M sem g t₀ D σ D₁ σ₁) (h' : PoolKeeps M sem g t₀ D₁ σ₁ D₂ σ₂) :
    PoolKeeps M sem g t₀ D σ D₂ σ₂ :=
  ⟨fun Qr hm hG => h'.good Qr hm (h.good Qr hm hG), fun hm => h'.main (h.main hm)⟩

theorem PoolKeeps.proof_of_step {σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N F : Finset 𝔸}
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D) (hs : t ∈ σ'.pool.dom) :
    PoolKeeps M sem g t₀ D σ (D ∪ N ∪ F) σ' :=
  ⟨.proof_of_step hst hd, fun h => hst.pool_mono_of_stays hs h⟩

theorem RInv.proof_leave9BA {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ) {t : 𝔸}
    {tc : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (tc, p))
    (he : Ended (Tree.forget tc)) :
    ∃ D' σ', RInv R sem t₀ g D' c m σ' ∧ σ'.pool = σ.pool.erase t ∧
      GoodKept M sem g D σ D' σ' := by
  obtain ⟨hR, hC⟩ := hI
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hs := hR.safe t tc p ht
  have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht)
  have h0 : Disjoint (∅ : Finset 𝔸) D := Finset.disjoint_empty_left _
  rcases he with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have ht0 : t = t₀ := hs.unfold.ret x rfl
    subst ht0
    have hst : Step M sem σ g t ∅ ∅ ((σ.dropThr t).putOut t x p) := Step.ret ht
    exact ⟨_, _, ⟨hR.of_step hst h0 (hst.whole hF (not_base_ret ht))
      fun _ => (hc.mono3 _ _).ret ht, hC.leave rfl rfl fun _ _ _ h => Or.inl h⟩, rfl,
      .proof_of_step hst h0⟩
  · obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node hκ
    obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := hs.unfold.stop κ rfl
    cases hth : σ.th.val t with
    | none =>
      obtain ⟨r', hst⟩ := can_stopRest (M := M) hF ht htok hp hth
      exact ⟨_, _, ⟨hR.of_step hst h0 (hst.whole hF (not_base_node ht))
        fun _ => ((hc.mono3 _ _).stopRest ht hao hth r').of_eq rfl rfl rfl,
        hC.leave rfl rfl fun _ _ _ h => Or.inl h⟩, rfl, .proof_of_step hst h0⟩
    | some e =>
      obtain ⟨Q', e⟩ := e
      obtain rfl : e = .running := (hc.run t Q' e hth).2 (FMap.mem_dom_of_eq_some ht)
      obtain rfl : Q' = Q := by
        have h1 := hF.agree.runs t Q' hth
        rw [Cfg.tok_whole hF.prod htok] at h1
        exact (congrArg Excl.val (Option.some.inj h1)).symm
      have hst := can_stop (M := M) (g := g) ht htok hth hp
      refine ⟨_, _, ⟨hR.of_step hst h0 (hst.whole hF (not_base_node ht))
        fun _ => ((hc.mono3 _ _).stop ht hao hth p).of_eq rfl rfl rfl,
        hC.leave rfl rfl fun a Qa pa h => ?_⟩, rfl, .proof_of_step hst h0⟩
      rcases FMap.insert_cases (m := σ.th) h with ⟨rfl, e⟩ | ⟨-, h'⟩
      · obtain ⟨-, e'⟩ := Prod.mk.inj e
        obtain rfl : pa = p := ThrE.stopped.inj e'
        exact Or.inr ⟨_, ht⟩
      · exact Or.inl h'

theorem RInv.proof_forward9BA {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', RInv R sem t₀ g D' c' m' σ' ∧ PoolKeeps M sem g t₀ D σ D' σ' := by
  obtain ⟨hR, hC⟩ := hI
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  cases hs with
  | @base σs 𝒱 i k v κ _ _ _ b V' htr hact hB hB' =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨hne, e, he, hpe, hstep⟩ := can_base_parts hF hp (hR.safe _ _ _ hp)
    obtain ⟨hactE, -⟩ := R.act_erase k v _ m B b V' m' hact
    obtain ⟨h', hj', hst, hF'⟩ := hstep B b _ hactE hd
    refine ⟨_, _, ⟨hR.of_step hst hd ⟨τ, hF'⟩ fun hsup =>
      (hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _)), ?_⟩,
      .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
    have h1 := hC.base (c' := κ' b) hp he hpe.1 hne (by rw [hui]; exact hact) hj'
    rwa [hui] at h1
  | @fork σs 𝒱 i κ _ a htr ha ha𝒱 ham =>
    obtain ⟨v₁, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain ⟨P, Qf⟩ := v₁
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hap : a ∉ σ.pool.dom := fun h => haD (hc.pool_sub h)
    have hao : a ∉ σ.out.dom := fun h => haD (hc.out_sub h)
    have hath : σ.th.val a = none := FMap.not_mem_dom_iff.1 fun h => haD (hc.th_sub h)
    have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hp)
    have ha₀ : a ≠ t₀ := fun e => haD (by rw [e]; exact hc.main)
    obtain ⟨pc, pp, pp', hsplit, hpp', hst⟩ := can_fork_parts (a := a) hF hp (hR.safe _ _ _ hp)
      hap hao hath (fun h => haD (hR.runs τ hF h))
    refine ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).fork hi hp (by simp) (fun h => haD (hc.thrD h)) ha₀ hap _ _ _ _ _
        (hsup _ _ _ (FMap.val_insert_self _ _ _))
        (hsup a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).of_eq rfl rfl rfl, ?_⟩,
      .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
    have h1 := hC.fork (c' := κ' (Sum.inl a)) (ca := κ' (Sum.inr PUnit.unit)) hp hsplit hpp' hta
    rwa [hui, untid_of_ne ha₀] at h1
  | @join σs 𝒱 i a κ _ htr hjr =>
    obtain ⟨hm, tr, hta, hend⟩ := St.joinReady_iff.1 hjr
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have ha₀ : a ≠ t₀ := fun e =>
      hc.fresh (e ▸ St.inl_mem_threads.1 (St.mem_threads.2 ⟨_, hta⟩))
    -- the child leaves the pool, if it has not
    obtain ⟨D₁, σ₁, hI₁, hap, hk₁⟩ : ∃ D₁ σ₁, RInv R sem t₀ g D₁ (σs, 𝒱) m σ₁ ∧
        a ∉ σ₁.pool.dom ∧ PoolKeeps M sem g t₀ D σ D₁ σ₁ := by
      by_cases hap : a ∈ σ.pool.dom
      · obtain ⟨⟨ca, pa⟩, hca⟩ := FMap.mem_dom_iff.1 hap
        obtain ⟨j, hj, hja, htj⟩ := hc.of_pool hca
        obtain rfl : j = Sum.inl a := hc.tid_inj hj (St.mem_threads.2 ⟨_, hta⟩) hja
        rw [hta] at htj
        obtain rfl := Option.some.inj htj
        obtain ⟨D₁, σ₁, hI₁, hp₁, hg₁⟩ := RInv.proof_leave9BA ⟨hR, hC⟩ hca hend
        exact ⟨D₁, σ₁, hI₁, by rw [hp₁, FMap.dom_erase]; exact Finset.notMem_erase _ _,
          hg₁, fun h => by
            rw [hp₁, FMap.dom_erase]; exact Finset.mem_erase.2 ⟨ha₀.symm, h⟩⟩
      · exact ⟨D, σ, ⟨hR, hC⟩, hap, .proof_refl⟩
    obtain ⟨hR₁, hC₁⟩ := hI₁
    have hc₁ := hR₁.corr
    obtain ⟨τ₁, hF₁⟩ := hR₁.whole
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc₁.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 ((hc₁.th a).1 hm)
    cases e with
    | running => exact (hap ((hc₁.run a Qa _ hth).1 rfl)).elim
    | stopped pq =>
      obtain ⟨p₀, p', hj, hp', hst⟩ := can_join_parts hF₁ hp (hR₁.safe _ _ _ hp) hth
      obtain ⟨τ', hF'⟩ := hst.whole hF₁ (not_base_node hp)
      refine ⟨_, _, ⟨hR₁.of_step hst (Finset.disjoint_empty_left _) ⟨τ', hF'⟩ fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth,
        ?_⟩, hk₁.proof_trans (.proof_of_step hst (Finset.disjoint_empty_left _)
          (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _)))⟩
      have h1 := hC₁.join (c' := κ' PUnit.unit) hp hj hth hp' hap ha₀
        (hF'.sub_thr (FMap.val_insert_self _ _ _))
      rwa [hui] at h1
  | @detach σs 𝒱 i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 hath
    obtain ⟨p', hj', hst⟩ := can_detach_parts hF hp (hR.safe _ _ _ hp) hth
    exact ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath,
      hC.detach hp (Sub.of_join_left hj').fst⟩,
      .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
  | @newlock σs 𝒱 i κ _ ℓ htr hl hl𝒱 hlm =>
    obtain ⟨Rf, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p₀, p', hj, hp', hst⟩ :=
      can_newlock_parts (ℓ := ℓ) hF hp (hR.safe _ _ _ hp) (hc.lk_none hlD)
    refine ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) Rf (.free r), ?_⟩,
      .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
    have e1 : p'.1 = p₀.1 := join_func hp'.1 (join_emp p₀.1)
    have h1 := hC.setLock (c' := κ' ℓ) (ℓ := ℓ) (r := r) (Rf := Rf) hp (Sub.of_join_left hj).fst
      (p' := p') (by rw [e1]; exact (Sub.of_join_right hj).fst)
    rwa [hui] at h1
  | @acquire σs 𝒱 i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨Rf, r, hlk⟩ := hc.lk_free hl
    obtain ⟨cl, p₀, p₁, p', hj, hp₁, hp', hst⟩ :=
      can_acquire_parts hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨τ', hF'⟩ := hst.whole hF (not_base_node hp)
    refine ⟨_, _, ⟨hR.of_step hst hd ⟨τ', hF'⟩ fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) Rf .held, ?_⟩,
      .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
    have e1 : p₁.1 = p₀.1 := join_func hp₁.1 (join_emp p₀.1)
    have h1 := hC.acquire (c' := κ' PUnit.unit) hp hlk (Sub.of_join_left hj).fst
      (p' := p') (by rw [← e1]; exact hp'.1) (hF'.sub_thr (FMap.val_insert_self _ _ _))
    rwa [hui] at h1
  | @release σs 𝒱 i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨Rf, hlk⟩ := hc.lk_held hl
    obtain ⟨cl, r, p₀, p₁, p', hj, hj₀, hp', hst⟩ :=
      can_release_parts hF hp (hR.safe _ _ _ hp) hlk
    refine ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) Rf (.free r), ?_⟩,
      .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
    have e1 : p'.1 = p₁.1 := join_func hp'.1 (join_emp p₁.1)
    have h1 := hC.setLock (c' := κ' PUnit.unit) (ℓ := ℓ) (r := r) (Rf := Rf) hp
      ((Sub.of_join_left hj₀).trans (Sub.of_join_left hj)).fst (p' := p')
      (by rw [e1]; exact ((Sub.of_join_right hj₀).trans (Sub.of_join_left hj)).fst)
    rwa [hui] at h1
  | @destroy σs 𝒱 i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨Rf, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p₀, p', hj, hp', hst⟩ := can_destroy_parts hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨τ', hF'⟩ := hst.whole hF (not_base_node hp)
    refine ⟨_, _, ⟨hR.of_step hst hd ⟨τ', hF'⟩ fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ,
      ?_⟩, .proof_of_step hst hd (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _))⟩
    have h1 := hC.destroy (c' := κ' PUnit.unit) hp hlk (Sub.of_join_left hj).fst
      (p' := p') hp'.1 (hF'.sub_thr (FMap.val_insert_self _ _ _))
    rwa [hui] at h1

end RAV

end SSA

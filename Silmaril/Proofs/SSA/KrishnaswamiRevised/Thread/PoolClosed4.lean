module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed4.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed4.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace RelRev

theorem proof_good (hR : RelRev M sem t₀ g D σs w σ) : GoodQRev M sem (mainPost t₀) D σ g := by
  obtain ⟨τ, hF⟩ := hR.whole
  exact ⟨⟨_, hF⟩, hR.safe⟩

theorem proof_whole_eq (hR : RelRev M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) := by
  obtain ⟨τ, h⟩ := hR.whole
  exact ⟨τ, hF.prod.func h.prod⟩

theorem proof_of_step {t : 𝔸} {B N : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    RelRev M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  have hG := hR.proof_good.step (fun _ _ _ _ _ h => h) hst hd
  have hsafe : ∀ t c p, σ'.pool.val t = some (c, p) →
      M.SafeDRev sem (mainPost t₀ t) (σ'.stopPost sem t) (D ∪ N ∪ supp w) c p :=
    fun t c p h => (hG.safe t c p h).weaken Finset.subset_union_left (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  refine ⟨hc fun t c p h => (hsafe t c p h).supports, hw, hsafe, fun τ' hF' => ?_⟩
  obtain ⟨τ, hF⟩ := hR.whole
  exact (hst.runs_sub hF hF').trans (Finset.union_subset
    ((hR.runs τ hF).trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (Finset.subset_union_right.trans Finset.subset_union_left))

theorem proof_gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRev M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ RelRev M sem t₀ g D' σs' w' σ' :=
  ⟨_, GStep.mk hF hst (Finset.disjoint_union_right.2 ⟨hd, hdw⟩), hR.proof_of_step hst hd hw hc⟩

theorem proof_gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRev M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ RelRev M sem t₀ g D' σs' w σ' :=
  hR.proof_gstep hF hst hd hdw (hst.whole hF hnb) hc

theorem proof_leave (hR : RelRev M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hs := hR.safe t c p ht
  have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht)
  have h0 : Disjoint (∅ : Finset 𝔸) D := Finset.disjoint_empty_left _
  have h0w : Disjoint (∅ : Finset 𝔸) (supp w) := Finset.disjoint_empty_left _
  rcases he with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have ht0 : t = t₀ := hs.unfold.ret x rfl
    subst ht0
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF (Step.ret ht) h0 h0w (not_base_ret ht)
      fun _ => (hc.mono3 _ _).ret ht
    exact ⟨D', _, h1, h2, rfl⟩
  · obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node hκ
    obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := hs.unfold.stop κ rfl
    cases hth : σ.th.val t with
    | none =>
      obtain ⟨r', hst⟩ := can_stopRest (M := M) hF ht htok hp hth
      obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst h0 h0w (not_base_node ht)
        fun _ => ((hc.mono3 _ _).stopRest ht hao hth r').of_eq rfl rfl rfl
      exact ⟨D', _, h1, h2, rfl⟩
    | some e =>
      obtain ⟨Q', e⟩ := e
      obtain rfl : e = .running := (hc.run t Q' e hth).2 (FMap.mem_dom_of_eq_some ht)
      obtain rfl : Q' = Q := by
        have h1 := hF.agree.runs t Q' hth
        rw [Cfg.tok_whole hF.prod htok] at h1
        exact (congrArg Excl.val (Option.some.inj h1)).symm
      have hst := can_stop (M := M) (g := g) ht htok hth hp
      obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst h0 h0w (not_base_node ht)
        fun _ => ((hc.mono3 _ _).stop ht hao hth p).of_eq rfl rfl rfl
      exact ⟨D', _, h1, h2, rfl⟩

theorem proof_flush (hR : RelRev M sem t₀ g D σs w σ) (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ := by
  generalize hn : σ.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing D σ with
  | _ n ih =>
    by_cases h0 : σ.pool.dom = ∅
    · exact ⟨D, σ, RunG.refl D σ, hR, h0⟩
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 h0
      obtain ⟨⟨c, p⟩, hcp⟩ := FMap.mem_dom_iff.1 ht
      obtain ⟨i, hi, -, htr⟩ := hR.corr.of_pool hcp
      obtain ⟨D₁, σ₁, hs, hR₁, hp⟩ := hR.proof_leave hcp (hdone i _ htr)
      have hlt : σ₁.pool.dom.card < n := by
        rw [← hn, hp, FMap.dom_erase]
        exact Finset.card_erase_lt_of_mem ht
      obtain ⟨D', σ', hrun, hR', h0'⟩ := ih _ hlt hR₁ rfl
      have hrun' := RunG.step hs hrun
      rw [Finset.union_empty] at hrun'
      exact ⟨D', σ', hrun', hR', h0'⟩

theorem proof_forward {B : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      RelRev M sem t₀ g D' σs' w' σ' := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hdw := hs.disjoint_w
  cases hs with
  | @base i k v κ _ _ _ b htr hact hB =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨h', hst, hF'⟩ := can_baseRev hF hp (hR.safe _ _ _ hp) hact hd
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep hF hst hd hdw ⟨τ, hF'⟩ fun hsup =>
      (hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @fork i κ _ a htr ha haw =>
    obtain ⟨v₁, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain ⟨P, Qf⟩ := v₁
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hap : a ∉ σ.pool.dom := fun h => haD (hc.pool_sub h)
    have hao : a ∉ σ.out.dom := fun h => haD (hc.out_sub h)
    have hath : σ.th.val a = none := FMap.not_mem_dom_iff.1 fun h => haD (hc.th_sub h)
    have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hp)
    obtain ⟨pc, pp', hst⟩ := can_forkRev (a := a) hF hp (hR.safe _ _ _ hp) hap hao hath
      (fun h => haD (hR.runs τ hF h))
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).fork hi hp (by simp) (fun h => haD (hc.thrD h))
        (fun e => haD (by rw [e]; exact hc.main)) hap _ _ _ _ _
        (hsup _ _ _ (FMap.val_insert_self _ _ _))
        (hsup a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).of_eq rfl rfl rfl
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @join i a κ _ htr hjr =>
    obtain ⟨hm, tr, hta, hend⟩ := St.joinReady_iff.1 hjr
    have hi := St.mem_threads.2 ⟨_, htr⟩
    -- the child leaves the pool, if it has not
    obtain ⟨D₁, σ₁, hrun, hR₁, hap⟩ : ∃ D₁ σ₁, RunG M sem g D σ ∅ D₁ σ₁ ∧
        RelRev M sem t₀ g D₁ σs w σ₁ ∧ a ∉ σ₁.pool.dom := by
      by_cases hap : a ∈ σ.pool.dom
      · obtain ⟨⟨ca, pa⟩, hca⟩ := FMap.mem_dom_iff.1 hap
        obtain ⟨j, hj, hja, htj⟩ := hc.of_pool hca
        obtain rfl : j = Sum.inl a := hc.tid_inj hj (St.mem_threads.2 ⟨_, hta⟩) hja
        rw [hta] at htj
        obtain rfl := Option.some.inj htj
        obtain ⟨D₁, σ₁, hs₁, hR₁, hp₁⟩ := hR.proof_leave hca hend
        exact ⟨D₁, σ₁, RunG.single hs₁, hR₁, by
          rw [hp₁, FMap.dom_erase]; exact Finset.notMem_erase _ _⟩
      · exact ⟨D, σ, RunG.refl _ _, hR, hap⟩
    have hc₁ := hR₁.corr
    obtain ⟨τ₁, hF₁⟩ := hR₁.whole
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc₁.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 ((hc₁.th a).1 hm)
    cases e with
    | running => exact (hap ((hc₁.run a Qa _ hth).1 rfl)).elim
    | stopped pq =>
      obtain ⟨p', hst⟩ := can_joinRev hF₁ hp (hR₁.safe _ _ _ hp) hth
      obtain ⟨D', h1, h2⟩ := hR₁.proof_gstep' hF₁ hst (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (not_base_node hp) fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
      exact ⟨D₁, σ₁, D', _, hrun, h1, h2⟩
  | @detach i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 hath
    obtain ⟨p', hst⟩ := can_detachRev hF hp (hR.safe _ _ _ hp) hth
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @newlock i κ _ ℓ htr hl hlw =>
    obtain ⟨R, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p', hst⟩ := can_newlockRev (ℓ := ℓ) hF hp (hR.safe _ _ _ hp) (hc.lk_none hlD)
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @acquire i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p', hst⟩ := can_acquireRev hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R .held
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @release i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, hlk⟩ := hc.lk_held hl
    obtain ⟨r, p', hst⟩ := can_releaseRev hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @destroy i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p', hst⟩ := can_destroyRev hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨D', h1, h2⟩ := hR.proof_gstep' hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩

theorem proof_backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : RelRev M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ RelRev M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRev M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  have hdD := (Finset.disjoint_union_right.1 hd).1
  have hdw := (Finset.disjoint_union_right.1 hd).2
  have hc := hR.corr
  have hdσ : Disjoint B (supp σs) := hdD.mono_right (supp_subset hc.supports)
  have hof : ∀ (σs' : St 𝔸 S X) (w' : W), (∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ')) →
      ((∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
        Corr t₀ (D ∪ N ∪ supp w) σs' σ') → RelRev M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
    fun σs' w' hw hcorr => hR.proof_of_step hst hdD hw hcorr
  have hwh := fun hnb => hst.whole hFz hnb
  cases hst with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    obtain ⟨rfl, hF'⟩ := fitsAt_base hFz ht he hpe hj' (κ b)
    refine Or.inr ⟨_, _, Machine.PoolStep.base htr hact hdσ, hof _ _ ⟨τ, hF'⟩ fun hs => ?_⟩
    exact (hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | fork _ _ hath hj =>
      have haD : a ∉ D := Finset.disjoint_singleton_left.1 hdD
      have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht)
      refine Or.inr ⟨_, _, Machine.PoolStep.fork htr (Finset.disjoint_singleton_left.1 hdσ)
        (Finset.disjoint_singleton_left.1 hdw), hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).fork hi ht (by simp) (fun h => haD (hc.thrD h))
        (fun e => haD (by rw [e]; exact hc.main)) hap _ _ _ _ _
        (hs _ _ _ (FMap.val_insert_self _ _ _))
        (hs a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).of_eq rfl rfl rfl
  | @stop κ p Q ht htok hth hpQ =>
    have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hFz.out (FMap.mem_dom_of_eq_some ht)
    refine Or.inl ⟨rfl, hof σs w (hwh (not_base_node ht)) fun _ =>
      ((hc.mono3 _ _).stop ht hao hth _).of_eq rfl rfl rfl, ?_⟩
    show (σ.pool.dom.erase t).card < _
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
  | @stopRest κ p r' Q ht htok hpQ hth hj =>
    have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hFz.out (FMap.mem_dom_of_eq_some ht)
    refine Or.inl ⟨rfl, hof σs w (hwh (not_base_node ht)) fun _ =>
      ((hc.mono3 _ _).stopRest ht hao hth r').of_eq rfl rfl rfl, ?_⟩
    show (σ.pool.dom.erase t).card < _
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
  | @ret x p ht =>
    have ht0 : t = t₀ := (hR.safe _ _ _ ht).unfold.ret x rfl
    subst ht0
    refine Or.inl ⟨rfl, hof σs w (hwh (not_base_ret ht)) fun _ => (hc.mono3 _ _).ret ht, ?_⟩
    show (σ.pool.dom.erase t).card < _
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ht)
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | join _ Q _ hj hth hj' =>
      refine Or.inr ⟨_, _, Machine.PoolStep.join htr (hc.joinReady hth),
        hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
  | @detach a κ p p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | detach _ Q e hj hQ hth he =>
      have hath : a ∈ σ.th.dom := FMap.mem_dom_of_eq_some hth
      refine Or.inr ⟨_, _, Machine.PoolStep.detach htr (St.joinable_iff.2 ((hc.th a).2 hath)),
        hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).detach hath
  | @newlock R κ p r p' ℓ T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | newlock _ _ _ hP hl hpR hj hj' =>
      refine Or.inr ⟨_, _, Machine.PoolStep.newlock htr (Finset.disjoint_singleton_left.1 hdσ)
        (Finset.disjoint_singleton_left.1 hdw), hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | acquire _ cl _ hh hj hl hj₁ hj' =>
      have hls : σs.lk.val ℓ = some LockSt.free := by rw [hc.lk ℓ, hl]; rfl
      refine Or.inr ⟨_, _, Machine.PoolStep.acquire htr hls,
        hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hls)) cl.fml .held
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | release _ cl _ hh hj hl hpR hj₀ hj' =>
      have hls : σs.lk.val ℓ = some LockSt.held := by rw [hc.lk ℓ, hl]; rfl
      refine Or.inr ⟨_, _, Machine.PoolStep.release htr hls,
        hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hls)) cl.fml (.free r)
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨i, hi, rfl, htr⟩ := hc.of_pool ht
    replace htr := htr.trans (congrArg some (Tree.forget_node _ _ κ))
    cases hact with
    | destroy _ R _ hj hl hj' =>
      have hls : σs.lk.val ℓ = some LockSt.free := by rw [hc.lk ℓ, hl]; rfl
      refine Or.inr ⟨_, _, Machine.PoolStep.destroy htr hls,
        hof _ _ (hwh (not_base_node ht)) fun hs => ?_⟩
      exact ((hc.mono3 _ _).setThr hi ht _ _ (hs _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ

theorem proof_backward {B : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ RelRev M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRev M sem t₀ g D' σs' w' σ' := by
  cases h with
  | mk hFz hst hd =>
    obtain ⟨τ, rfl⟩ := hR.proof_whole_eq hFz
    exact hR.proof_backward_step hFz hst hd

end RelRev

end Pool

end SSA

module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Prefixes
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/-! Realize a scheduler choice. Adapted from **Neel Krishnaswami**’s
`RelRev.leave` and `RelRev.forward`. The new argument uses local trichotomy
and inversion instead of any continuation safety assumptions.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Proofs

private theorem gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Match M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : TreeNames (D ∪ N ∪ supp w) σ' → Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Match M sem t₀ g D' σs' w' σ' :=
  ⟨_, GStep.mk hF hst (Finset.disjoint_union_right.2 ⟨hd, hdw⟩), of_step hR hst (Finset.disjoint_union_right.mpr ⟨hd, hdw⟩) hw hc⟩

private theorem gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Match M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : TreeNames (D ∪ N ∪ supp w) σ' → Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Match M sem t₀ g D' σs' w σ' :=
  gstep hR hF hst hd hdw (hst.whole hF hnb) hc

theorem leave (hR : Match M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ Match M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht)
  have h0 : Disjoint (∅ : Finset 𝔸) D := Finset.disjoint_empty_left _
  have h0w : Disjoint (∅ : Finset 𝔸) (supp w) := Finset.disjoint_empty_left _
  rcases he with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have ht0 : t = t₀ := hR.principal ht
    subst ht0
    obtain ⟨D', h1, h2⟩ := gstep' hR hF (Step.ret ht) h0 h0w (not_base_ret ht)
      fun _ => (hc.mono3 _ _).ret ht
    exact ⟨D', _, h1, h2, rfl⟩
  · obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node hκ
    obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := permitted hR ht
    cases hth : σ.th.val t with
    | none =>
      obtain ⟨r', hst⟩ := can_stopRest (M := M) hF ht htok hp hth
      obtain ⟨D', h1, h2⟩ := gstep' hR hF hst h0 h0w (not_base_node ht)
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
      obtain ⟨D', h1, h2⟩ := gstep' hR hF hst h0 h0w (not_base_node ht)
        fun _ => ((hc.mono3 _ _).stop ht hao hth p).of_eq rfl rfl rfl
      exact ⟨D', _, h1, h2, rfl⟩

/-- A fixed unblocked head can step. Use inversion to identify the exact
table effect for the five operations with no fresh choice. -/
private theorem nonwaiting (hR : Match M sem t₀ g D σs w σ) {t : 𝔸}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.node a κ, p))
    (nw : ¬ LocalOutcomes.NodeWaits M σ w a) : LocalOutcomes.CanStep M sem D σ g t := by
  obtain ⟨_, fit⟩ := hR.whole
  have nf := mt (LocalOutcomes.threadFault_node (κ := κ)).mp (not_not.mpr (permitted hR ht))
  exact (LocalOutcomes.canStep_iff fit ht nf D).mpr
    ⟨(Tree.bot_ne_node _ _).symm, mt LocalOutcomes.waits_node.mp nw⟩

theorem forward {B : Finset 𝔸} (hR : Match M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      Match M sem t₀ g D' σs' w' σ' := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hdw := hs.disjoint_w
  cases hs with
  | @base i k v κ _ _ _ b htr hact hB =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨h', hst, hF'⟩ := LocalOutcomes.base_step hF hp (permitted hR hp) hact hd
    obtain ⟨D', h1, h2⟩ := gstep hR hF hst hd hdw ⟨τ, hF'⟩ fun hsup =>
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
    obtain ⟨prec, pc, pp, mem, split⟩ := permitted hR hp
    obtain ⟨pp', hst⟩ := LocalOutcomes.fork_step (M := M) hF hp prec mem split hap hao hath
      (fun h => haD (hR.runs τ hF h))
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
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
        Match M sem t₀ g D₁ σs w σ₁ ∧ a ∉ σ₁.pool.dom := by
      by_cases hap : a ∈ σ.pool.dom
      · obtain ⟨⟨ca, pa⟩, hca⟩ := FMap.mem_dom_iff.1 hap
        obtain ⟨j, hj, hja, htj⟩ := hc.of_pool hca
        obtain rfl : j = Sum.inl a := hc.tid_inj hj (St.mem_threads.2 ⟨_, hta⟩) hja
        rw [hta] at htj
        obtain rfl := Option.some.inj htj
        obtain ⟨D₁, σ₁, hs₁, hR₁, hp₁⟩ := leave hR hca hend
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
      obtain ⟨_, _, _, hst, _⟩ := nonwaiting hR₁ hp (by
        rintro ⟨_, h⟩
        cases Option.some.inj (hth.symm.trans h))
      obtain ⟨_, _, _, rfl, rfl, act, rfl⟩ := hst.join_inv hp
      obtain ⟨_, _, _, _, _, rfl⟩ := act.join_inv
      obtain ⟨D', h1, h2⟩ := gstep' hR₁ hF₁ hst (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (not_base_node hp) fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
      exact ⟨D₁, σ₁, D', _, hrun, h1, h2⟩
  | @detach i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨_, _, _, hst, _⟩ := nonwaiting hR hp id
    obtain ⟨_, _, rfl, rfl, act, rfl⟩ := hst.detach_inv hp
    obtain ⟨_, _, _, _, _, _, rfl⟩ := act.detach_inv
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @newlock i κ _ ℓ htr hl hlw =>
    obtain ⟨R, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨prec, r, p₀, mem, split⟩ := permitted hR hp
    obtain ⟨p', hst⟩ := LocalOutcomes.newlock_step (M := M) hF hp prec mem split (hc.lk_none hlD)
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @acquire i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨_, _, _, hst, _⟩ := nonwaiting hR hp (by
      rintro ⟨_, h⟩
      cases Option.some.inj (hlk.symm.trans h))
    obtain ⟨_, _, _, rfl, rfl, act, rfl⟩ := hst.acquire_inv hp
    obtain ⟨cl, _, _, _, _, _, _, _, rfl⟩ := act.acquire_inv
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) cl.fml .held
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @release i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨_, _, _, hst, _⟩ := nonwaiting hR hp id
    obtain ⟨r, _, _, rfl, rfl, act, rfl⟩ := hst.release_inv hp
    obtain ⟨cl, _, _, _, _, _, _, _, _, rfl⟩ := act.release_inv
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) cl.fml (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @destroy i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨_, _, _, hst, _⟩ := nonwaiting hR hp id
    obtain ⟨_, _, _, rfl, rfl, act, rfl⟩ := hst.destroy_inv hp
    obtain ⟨_, _, _, _, _, rfl⟩ := act.destroy_inv
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩

end Proofs

end SSA.Refinement.SchedulerAdequacy

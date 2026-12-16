module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Backward
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Proofs

theorem gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Related M sem Post t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Related M sem Post t₀ g D' σs' w' σ' :=
  let fresh := Finset.disjoint_union_right.mpr ⟨hd, hdw⟩
  let one := GStep.mk hF hst fresh
  ⟨_, one, hR.of_step hst fresh hw (hc (hR.future (RunG.single one)).2)⟩

theorem gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Related M sem Post t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Related M sem Post t₀ g D' σs' w σ' :=
  gstep hR hF hst hd hdw (hst.whole hF hnb) hc

theorem leave (hR : Related M sem Post t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ Related M sem Post t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hs := hR.noFault ht
  have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht)
  have h0 : Disjoint (∅ : Finset 𝔸) D := Finset.disjoint_empty_left _
  have h0w : Disjoint (∅ : Finset 𝔸) (supp w) := Finset.disjoint_empty_left _
  rcases he with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have ht0 : t = t₀ := hR.ret_only ht
    subst ht0
    obtain ⟨D', h1, h2⟩ := gstep' hR hF (Step.ret ht) h0 h0w (not_base_ret ht)
      fun _ => (hc.mono3 _ _).ret ht
    exact ⟨D', _, h1, h2, rfl⟩
  · obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node hκ
    obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := not_thrFault_stop hs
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

theorem flush (hR : Related M sem Post t₀ g D σs w σ) (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ Related M sem Post t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ := by
  generalize hn : σ.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing D σ with
  | _ n ih =>
    by_cases h0 : σ.pool.dom = ∅
    · exact ⟨D, σ, RunG.refl D σ, hR, h0⟩
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 h0
      obtain ⟨⟨c, p⟩, hcp⟩ := FMap.mem_dom_iff.1 ht
      obtain ⟨i, hi, -, htr⟩ := hR.corr.of_pool hcp
      obtain ⟨D₁, σ₁, hs, hR₁, hp⟩ := leave hR hcp (hdone i _ htr)
      have hlt : σ₁.pool.dom.card < n := by
        rw [← hn, hp, FMap.dom_erase]
        exact Finset.card_erase_lt_of_mem ht
      obtain ⟨D', σ', hrun, hR', h0'⟩ := ih _ hlt hR₁ rfl
      have hrun' := RunG.step hs hrun
      rw [Finset.union_empty] at hrun'
      exact ⟨D', σ', hrun', hR', h0'⟩

theorem forward {B : Finset 𝔸} (hR : Related M sem Post t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      Related M sem Post t₀ g D' σs' w' σ' := by
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hdw := hs.disjoint_w
  cases hs with
  | @base i k v κ _ _ _ b htr hact hB =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨h', hst, hF'⟩ := Pool.step_base hF hp (hR.noFault hp) hact hd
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
    obtain ⟨pc, pp', hst⟩ := Pool.step_fork (a := a) hF hp (hR.noFault hp) hap hao hath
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
        Related M sem Post t₀ g D₁ σs w σ₁ ∧ a ∉ σ₁.pool.dom := by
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
      obtain ⟨p', hst⟩ := Pool.step_join hF₁ hp (hR₁.noFault hp) hth
      obtain ⟨D', h1, h2⟩ := gstep' hR₁ hF₁ hst (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (not_base_node hp) fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth
      exact ⟨D₁, σ₁, D', _, hrun, h1, h2⟩
  | @detach i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨p', hst⟩ := Pool.step_detach hF hp (hR.noFault hp)
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @newlock i κ _ ℓ htr hl hlw =>
    obtain ⟨R, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p', hst⟩ := Pool.step_newlock (ℓ := ℓ) hF hp (hR.noFault hp) (hc.lk_none hlD)
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @acquire i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p', hst⟩ := Pool.step_acquire hF hp (hR.noFault hp) hlk
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R .held
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @release i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨R, r, p', hst⟩ := Pool.step_release hF hp (hR.noFault hp)
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) R (.free r)
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩
  | @destroy i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    obtain ⟨r, p', hst⟩ := Pool.step_destroy hF hp (hR.noFault hp)
    obtain ⟨D', h1, h2⟩ := gstep' hR hF hst hd hdw (not_base_node hp) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ
    exact ⟨D, σ, D', _, RunG.refl _ _, h1, h2⟩

end Proofs
end SSA.Refinement.ClosedOutcomes

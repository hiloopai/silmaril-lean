module

public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Join

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

-- Adapt Neel Krishnaswami's RA/Forward.lean to the indexed run
-- invariant. Retain the annotated SC run with the same bound names.
theorem forward {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : Linked R sem Post t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', RunG M sem g D σ B D' σ' ∧ Linked R sem Post t₀ g D' c' m' σ' := by
  obtain ⟨hR, hC, main⟩ := hI
  have fresh : Disjoint B (D ∪ supp (R.erase m)) :=
    Finset.disjoint_union_right.mpr ⟨hd, hs.disjoint_mem.mono_right (R.supp_erase m)⟩
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  cases hs with
  | @base σs 𝒱 i k v κ _ _ _ b V' htr hact hB hB' =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have ok := local_ok hR hp
    have hne := not_thrFault_step ok
    obtain ⟨e, he, hpe⟩ := others hF hp
    have hactE := (R.act_erase k v _ m B b V' m' hact).1
    obtain ⟨h', hj'⟩ := (not_thrFault_act ok hpe.1).2 _ _ _ hactE hd
    have hst := Step.base (sem := sem) hp he hpe hactE hj'
    have hF' := (fitsAt_base hF hp he hpe hj' (κ' b)).2
    refine ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh ⟨τ, hF'⟩ fun hsup =>
      (hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _)), ?_, Finset.mem_insert_of_mem main⟩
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
    obtain ⟨pc, pp, pp', hsplit, hpp', hst⟩ := fork_parts (a := a) hF hp (local_ok hR hp)
      hap hao hath (fun h => haD (hR.runs τ hF h))
    refine ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).fork hi hp (by simp) (fun h => haD (hc.thrD h)) ha₀ hap _ _ _ _ _
        (hsup _ _ _ (FMap.val_insert_self _ _ _))
        (hsup a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).of_eq rfl rfl rfl,
      ?_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem main)⟩
    have h1 := hC.fork (c' := κ' (Sum.inl a)) (ca := κ' (Sum.inr PUnit.unit)) hp hsplit hpp' hta
    rwa [hui, untid_of_ne ha₀] at h1
  | @join σs 𝒱 i a κ _ htr hjr =>
    obtain ⟨hm, tr, hta, hend⟩ := St.joinReady_iff.1 hjr
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have ha₀ : a ≠ t₀ := fun e =>
      hc.fresh (e ▸ St.inl_mem_threads.1 (St.mem_threads.2 ⟨_, hta⟩))
    obtain ⟨D₁, σ₁, before, ⟨hR₁, hC₁, main₁⟩, hap⟩ := retire ⟨hR, hC, main⟩ hjr
    have hc₁ := hR₁.corr
    obtain ⟨τ₁, hF₁⟩ := hR₁.whole
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc₁.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 ((hc₁.th a).1 hm)
    cases e with
    | running => exact (hap ((hc₁.run a Qa _ hth).1 rfl)).elim
    | stopped pq =>
      obtain ⟨p₀, p', hj, hp', hst⟩ := join_parts hF₁ hp (local_ok hR₁ hp) hth
      obtain ⟨τ', hF'⟩ := hst.whole hF₁ (not_base_node hp)
      have hd₁ := Finset.disjoint_empty_left (D₁ ∪ supp (R.erase m))
      have path := before.trans (RunG.single (.mk hF₁ hst hd₁))
      rw [Finset.union_empty] at path
      refine ⟨_, _, path, next hR₁ hst hd₁ ⟨τ', hF'⟩ fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth,
        ?_, Finset.mem_insert_of_mem main₁⟩
      have h1 := hC₁.join (c' := κ' PUnit.unit) hp hj hth hp' hap ha₀
        (hF'.sub_thr (FMap.val_insert_self _ _ _))
      rwa [hui] at h1
  | @detach σs 𝒱 i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 hath
    obtain ⟨p', hj', hst⟩ := detach_parts hF hp (local_ok hR hp) hth
    exact ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath,
      hC.detach hp (Sub.of_join_left hj').fst, Finset.mem_insert_of_mem main⟩
  | @newlock σs 𝒱 i κ _ ℓ htr hl hl𝒱 hlm =>
    obtain ⟨Rf, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p₀, p', hj, hp', hst⟩ :=
      newlock_parts (ℓ := ℓ) hF hp (local_ok hR hp) (hc.lk_none hlD)
    refine ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) Rf (.free r), ?_, Finset.mem_insert_of_mem main⟩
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
      acquire_parts hF hp (local_ok hR hp) hlk
    obtain ⟨τ', hF'⟩ := hst.whole hF (not_base_node hp)
    refine ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh ⟨τ', hF'⟩ fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) Rf .held, ?_, Finset.mem_insert_of_mem main⟩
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
      release_parts hF hp (local_ok hR hp) hlk
    refine ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) Rf (.free r), ?_, Finset.mem_insert_of_mem main⟩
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
    obtain ⟨p₀, p', hj, hp', hst⟩ := destroy_parts hF hp (local_ok hR hp) hlk
    obtain ⟨τ', hF'⟩ := hst.whole hF (not_base_node hp)
    refine ⟨_, _, RunG.single (.mk hF hst fresh), next hR hst fresh ⟨τ', hF'⟩ fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ,
      ?_, Finset.mem_insert_of_mem main⟩
    have h1 := hC.destroy (c' := κ' PUnit.unit) hp hlk (Sub.of_join_left hj).fst
      (p' := p') hp'.1 (hF'.sub_thr (FMap.val_insert_self _ _ _))
    rwa [hui] at h1

end SSA.Refinement.ClosedOver.Proofs

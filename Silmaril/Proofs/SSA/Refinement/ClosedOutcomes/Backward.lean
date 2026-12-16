module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Invariant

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

theorem backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : Related M sem Post t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ Related M sem Post t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Related M sem Post t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  have hdD := (Finset.disjoint_union_right.1 hd).1
  have hdw := (Finset.disjoint_union_right.1 hd).2
  have hc := hR.corr
  have hdσ : Disjoint B (supp σs) := hdD.mono_right (supp_subset hc.supports)
  have hof : ∀ (σs' : St 𝔸 S X) (w' : W), (∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ')) →
      ((∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
        Corr t₀ (D ∪ N ∪ supp w) σs' σ') → Related M sem Post t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
    fun σs' w' hw hcorr => hR.of_step hst hd hw (hcorr (hR.future (RunG.single (.mk hFz hst hd))).2)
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
    have ht0 : t = t₀ := hR.ret_only ht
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

theorem backward {B : Finset 𝔸} (hR : Related M sem Post t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ Related M sem Post t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Related M sem Post t₀ g D' σs' w' σ' := by
  cases h with
  | mk hFz hst hd =>
    obtain ⟨τ, rfl⟩ := hR.whole_eq hFz
    exact backward_step hR hFz hst hd

end Proofs
end SSA.Refinement.ClosedOutcomes

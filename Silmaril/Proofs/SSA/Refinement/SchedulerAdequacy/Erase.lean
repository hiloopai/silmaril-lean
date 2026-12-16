module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Prefixes

/-! Erase a step of a valid pool. Adapted from **Neel Krishnaswami**’s
`RelRev.backward_step` using reachable outboxes and tree support.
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

theorem backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : Match M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ Match M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Match M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  have hdD := (Finset.disjoint_union_right.1 hd).1
  have hdw := (Finset.disjoint_union_right.1 hd).2
  have hc := hR.corr
  have hdσ : Disjoint B (supp σs) := hdD.mono_right (supp_subset hc.supports)
  have hof : ∀ (σs' : St 𝔸 S X) (w' : W), (∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ')) →
      (TreeNames (D ∪ N ∪ supp w) σ' →
        Corr t₀ (D ∪ N ∪ supp w) σs' σ') → Match M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
    fun σs' w' hw hcorr => of_step hR hst hd hw hcorr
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
    have ht0 : t = t₀ := hR.principal ht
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

theorem backward {B : Finset 𝔸} (hR : Match M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ Match M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Match M sem t₀ g D' σs' w' σ' := by
  cases h with
  | mk hFz hst hd =>
    obtain ⟨τ, rfl⟩ := whole_eq hR hFz
    exact backward_step hR hFz hst hd

end Proofs

end SSA.Refinement.SchedulerAdequacy

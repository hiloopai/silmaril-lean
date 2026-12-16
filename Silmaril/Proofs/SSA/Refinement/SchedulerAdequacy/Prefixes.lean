module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Defs
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Names

/-! Reachable heads and initial correspondence. The initialization adapts
Neel Krishnaswami’s `RelRev.init` to run validity.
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

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

theorem validPrefixes (hv : Pool.ValidRuns M sem Q (fun _ => ∅) D c k)
    (ht : t₀ ∈ D) (hk : supp k ⊆ D) (hg : supp g ⊆ D) (hf : Fits sem (Cfg.closed t₀ c k) g) :
    ValidPrefixes M sem t₀ g D (Cfg.closed t₀ c k) := by
  intro B D' σ' path
  have ok := hv.runs (Pool.Env.still X g) D PUnit.unit t₀ _ none (Finset.Subset.refl D)
    (start_still hg ht hk) (stopOk_empty none) hf D' σ' PUnit.unit (reach_still_iff.mpr ⟨B, path⟩)
  exact ⟨ok.nofault, fun t x p h => (ok.out t x p h).1⟩

theorem nofault (hR : Match M sem t₀ g D σs w σ) : ¬ LFault M sem D σ :=
  (hR.valid _ _ _ (.refl D σ)).1

theorem permitted (hR : Match M sem t₀ g D σs w σ) {t : 𝔸} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (h : σ.pool.val t = some (Tree.node a κ, k)) : LocalOutcomes.Permitted M sem D (σ.tok.val t) k a := by
  by_contra neg
  exact nofault hR (LocalOutcomes.lfault_iff.mpr ⟨_, _, _, h, a, κ, rfl, neg⟩)

/-- Test the outbox after one silent step, even if some other thread can never finish. -/
theorem principal (hR : Match M sem t₀ g D σs w σ) {t : 𝔸} {x : X}
    (ht : σ.pool.val t = some (Tree.ret x, k)) : t = t₀ := by
  obtain ⟨_, fit⟩ := hR.whole
  have st := GStep.mk (D := D) fit (Step.ret (M := M) ht) (Finset.disjoint_empty_left _)
  exact (hR.valid _ _ _ (RunG.single st)).2 t x k (FMap.val_insert_self _ _ _)

theorem whole_eq (hR : Match M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) := by
  obtain ⟨τ, h⟩ := hR.whole
  exact ⟨τ, hF.prod.func h.prod⟩

theorem of_step {t : 𝔸} {B N : Finset 𝔸} (hR : Match M sem t₀ g D σs w σ)
    (st : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w))
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : TreeNames (D ∪ N ∪ supp w) σ' → Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    Match M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  obtain ⟨τ, fit⟩ := hR.whole
  have hs : TreeNames (D ∪ N ∪ supp w) σ' := fun t c p ht =>
    (treeNames_step hR.names st t c p ht).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  refine ⟨hc hs, hw, hs, ?_, ?_⟩
  · exact fun _ _ _ tail => hR.valid _ _ _ (.step (.mk fit st hd) tail)
  · intro τ' fit'
    exact (st.runs_sub fit fit').trans
      ((Finset.union_subset_union_left (hR.runs τ fit)).trans Finset.subset_union_left)

theorem init (hs : Supports (↑D : Set 𝔸) c) (hv : ValidPrefixes M sem t₀ g D (Cfg.closed t₀ c k))
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    Match M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
  have hsup : Supports (↑D : Set 𝔸) (Tree.forget c) := Tree.forget_supports hs
  have hmain : (St.init (Tree.forget c) : St 𝔸 S X).tree Thr.main = some (Tree.forget c) :=
    St.tree_init_main ⟨D, hsup⟩
  have htree : ∀ (i : Thr 𝔸) (tr : Tree (thrSig 𝔸 S).R X),
      (St.init (Tree.forget c) : St 𝔸 S X).tree i = some tr →
        i = Thr.main ∧ tr = Tree.forget c := by
    intro i tr h
    cases i with
    | inl a =>
      rw [St.tree_inl, St.thr_init] at h
      cases h
    | inr u => exact ⟨rfl, (Option.some.inj (hmain.symm.trans h)).symm⟩
  refine ⟨?_, ⟨τ, hF⟩, fun t c' p h => ?_, hv, fun τ' hF' => ?_⟩
  · refine
      { main := ht₀
        fresh := by rw [St.thr_init]; exact Finset.notMem_empty _
        thrD := by rw [St.thr_init]; exact Finset.empty_subset _
        lkD := by rw [St.lk_init]; exact Finset.empty_subset _
        sup := fun i tr h => by
          obtain ⟨-, rfl⟩ := htree i tr h
          exact hsup
        tree := fun i tr h => by
          obtain ⟨rfl, rfl⟩ := htree i tr h
          exact Or.inl ⟨c, k, FMap.val_single_self _ _, rfl⟩
        pool := fun a ha => by
          have ha' : a ∈ ({t₀} : Finset 𝔸) := ha
          rw [Finset.mem_singleton] at ha'
          exact ⟨Thr.main, St.main_mem_threads _, ha'.symm⟩
        out := fun a ha => (Finset.notMem_empty a ha).elim
        th := fun a => by
          unfold St.mode
          rw [St.thr_init]
          exact ⟨fun h => (by cases h), fun h => (Finset.notMem_empty a h).elim⟩
        run := fun a Q e h => nomatch h
        lk := fun ℓ => by
          rw [St.lk_init]
          rfl }
  · by_cases ht : t = t₀
    · subst ht
      have h' : some (c, k) = some (c', p) := (FMap.val_single_self _ _).symm.trans h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact hs
    · have h' : (FMap.single t₀ (c, k)).val t = some (c', p) := h
      rw [FMap.val_single_of_ne ht] at h'
      cases h'
  · obtain rfl : τ' = τ := (Prod.mk.inj (hF'.prod.func hF.prod)).2
    exact hτ

end Proofs

end SSA.Refinement.SchedulerAdequacy

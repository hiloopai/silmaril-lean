module

public import Silmaril.SSA.LocalDivergence.Defs

/-! Changing the compatible frame of Neel Krishnaswami's good pool. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

omit [Nominal A X] [Nominal A F] in
theorem reframe {a : S.Act} {b : S.R a} {p e z y z₁ e₂ z₂ : W}
    (hw : NomSepAlg.W1 A W) (hl : M.LocalAct a) (hs : M.step a p ≠ none)
    (h : Machine.ActStep M a z B b z₁) (hd : Disjoint B (supp a))
    (hj : Join p e z) (hk : Join y e z₁) (hj₂ : Join p e₂ z₂)
    (he : Disjoint B (supp z₂)) :
    ∃ w, Machine.ActStep M a z₂ B b w ∧ Join y e₂ w := by
  obtain ⟨O, ho, hm, hb, hz⟩ := h
  rw [hw _ _ _ hj] at hz
  have ha := Disjoint.mono_right Finset.subset_union_right hz
  have ha₂ : Disjoint B (supp e₂) := Disjoint.mono_right
    (show supp e₂ ⊆ supp z₂ by rw [hw _ _ _ hj₂]; exact Finset.subset_union_right) he
  obtain ⟨w, O', hk₂, ho', hm'⟩ := hl.move hs hj ho hm hb hd (by rwa [hw _ _ _ hj]) hk hj₂ ha₂
  refine ⟨w, ⟨O', ho', hm', ?_, he⟩, hk₂⟩
  rw [supp_prod, hw _ _ _ hk] at hb
  rw [supp_prod, hw _ _ _ hk₂]
  intro i hi
  have := hb hi
  simp only [Finset.mem_union] at this ⊢
  exact this.imp_right fun h => Or.inl (h.resolve_right (Finset.disjoint_left.mp ha hi))

theorem supports_whole (hσ : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) {z : Part A W F} (hj : BigJoin (σ.part g) σ.slots z) :
    supp z.1 ⊆ D ∧ z.2.2.2.dom ⊆ D := by
  have hy := supp_subset (Cfg.supports_prod hσ (supports_iff_supp.mpr hg) hj)
  rw [supp_prod z.1 z.2, supp_prod z.2.1 z.2.2, supp_prod z.2.2.1 z.2.2.2] at hy
  simp only [Finset.union_subset_iff] at hy
  exact ⟨hy.1, (FMap.dom_subset_supp _).trans hy.2.2.2⟩

theorem step (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ g) (hσ : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) (hg' : supp g' ⊆ D) (hf : Fits sem σ g')
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    ∃ N', Step M sem σ g' t B N' σ' ∧ D ∪ N' = D ∪ N := by
  obtain ⟨z₂, hf⟩ := hf
  have hz₂ := supports_whole hσ hg' hf.prod
  cases h with
  | @base k v κ p e z _ b w' y ht he hj ha hk =>
    have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
    have hpart : σ.part g (.thr t) = p := Cfg.part_thr_of (g := g) ht
    have hz := (supports_whole hσ hg (BigJoin.of_take hi he (hpart.symm ▸ hj))).1
    obtain ⟨e₂, he₂, hj₂⟩ := hf.prod.take hi
    rw [Cfg.part_thr_of ht] at hj₂
    have safe := (hs.safe _ _ _ ht).unfold
    have hn := (safe.base k v κ rfl _ _ (join_emp _)).1
    have hdv : Disjoint B (supp (ActSig.Act.mk (S := S) k v)) := by
      apply Disjoint.mono_right _ hd
      exact supp_subset (fun π hπ =>
        congrArg (ActSig.Act.mk k) (Tree.supports_node_arg safe.sup π hπ))
    obtain ⟨w, ha₂, hk₂⟩ := reframe hw (hl _) hn ha hdv hj.1 hk hj₂.1
      (Disjoint.mono_right hz₂.1 hd)
    refine ⟨_, .base ht he₂ hj₂ ha₂ hk₂, ?_⟩
    rw [supp_prod, supp_prod, hw _ _ _ hk, hw _ _ _ hk₂]
    have heD := (Finset.union_subset_iff.mp ((hw _ _ _ hj.1) ▸ hz)).2
    have he₂D := (Finset.union_subset_iff.mp ((hw _ _ _ hj₂.1) ▸ hz₂.1)).2
    ext i
    simp only [Finset.mem_union]
    grind
  | fork ht hp hc hj hn ho hact _ _ =>
    exact ⟨_, .fork ht hp hc hj hn ho hact hf.prod
      (fun ha => Finset.disjoint_singleton_left.mp hd (hz₂.2 ha)), rfl⟩
  | stop ht hk hu hv => exact ⟨_, .stop ht hk hu hv, rfl⟩
  | stopRest ht hk hu hv hj => exact ⟨_, .stopRest ht hk hu hv hj, rfl⟩
  | ret ht => exact ⟨_, .ret ht, rfl⟩
  | join ht ha => exact ⟨_, .join ht ha, rfl⟩
  | detach ht ha => exact ⟨_, .detach ht ha, rfl⟩
  | newlock ht ha => exact ⟨_, .newlock ht ha, rfl⟩
  | acquire ht ha => exact ⟨_, .acquire ht ha, rfl⟩
  | release ht ha => exact ⟨_, .release ht ha, rfl⟩
  | destroy ht ha => exact ⟨_, .destroy ht ha, rfl⟩

end SSA.LocalDivergence.Proofs

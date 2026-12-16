module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms

/-! Names and outbox posts along Neel Krishnaswami's annotated pool runs.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {σ σ' : Cfg A S W F X} {g : Part A W F} {D D' B : Finset A}
  {Q : A → Finset A → Set (X × Part A W F)}

private theorem step_names {t : A} {N : Finset A} {z : Part A W F}
    (hI : M.NoInvent) (hc : Supports (↑D : Set A) σ) (hw : supp z.1 ⊆ D)
    (hf : FitsAt sem σ g z) (h : Step M sem σ g t B N σ') : N ⊆ D ∪ B := by
  cases h with
  | @base k v κ p e r B b w' h' ht he hj ha hj' =>
    obtain rfl := (fitsAt_base hf ht he hj hj' (κ b)).1
    have hv : supp (⟨k, v⟩ : S.Act) ⊆ D := by
      rw [ActSig.supp_act]
      exact supp_subset (Tree.supports_node_arg (S := thrSigF A F S) (k := .inl k)
        (Cfg.supports_thr hc ht).2.1)
    obtain ⟨O, ho, hm, -⟩ := ha
    have hres := hI _ _ _ ho _ hm
    rw [Res.supp_mk] at hres
    refine Finset.union_subset (hw.trans Finset.subset_union_left) ?_
    intro a ha
    by_cases hb : a ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ ((Finset.union_subset hv hw) (hres (Finset.mem_sdiff.mpr ⟨ha, hb⟩)))
  | join _ h | acquire _ h | destroy _ h =>
    exact (h.given_subset (Cfg.supports_tbl hc)).trans Finset.subset_union_left
  | fork | newlock => exact Finset.subset_union_right
  | _ => exact Finset.empty_subset _

/-- With a supported initial pool and fixed frame, only binders can
extend global knowledge. Every binder enters it, even if later destroyed. -/
theorem pool_names (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hr : RunG M sem g D σ B D' σ') (hc : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) : D' = D ∪ B ∧ Supports (↑D' : Set A) σ' := by
  induction hr with
  | refl => exact ⟨(Finset.union_empty _).symm, hc⟩
  | @step D D₁ D' σ σ₁ σ' B C h _ ih =>
    cases h with
    | @mk _ t _ N z hf hst _ =>
      have hz := supp_subset (Cfg.supports_prod hc (supports_iff_supp.mpr hg) hf.prod)
      have hw : supp z.1 ⊆ D := (show supp z.1 ⊆ supp z by
        rw [show supp (𝔸 := A) z = supp z.1 ∪ supp z.2 from supp_prod _ _]
        exact Finset.subset_union_left).trans hz
      have hn := step_names hI hc hw hf hst
      have eq : D ∪ N ∪ supp z.1 = D ∪ B := Finset.Subset.antisymm
        (Finset.union_subset (Finset.union_subset Finset.subset_union_left hn)
          (hw.trans Finset.subset_union_left))
        ((Finset.union_subset_union_right hst.made_subset).trans Finset.subset_union_left)
      obtain ⟨hD, hs⟩ := ih ((hst.supports hW hc).mono (Finset.coe_subset.mpr Finset.subset_union_left))
        ((hg.trans Finset.subset_union_left).trans Finset.subset_union_left)
      exact ⟨by rw [hD, eq, Finset.union_assoc], hs⟩

private theorem step_out {t : A} {N : Finset A}
    (hG : GoodQ M sem Q D σ g) (ho : ∀ a u, σ.out.val a = some u → u ∈ Q a D)
    (hst : Step M sem σ g t B N σ') : ∀ a u, σ'.out.val a = some u → u ∈ Q a D := by
  cases hst with
  | @ret x p ht =>
    intro a u heu
    change (σ.out.insert t (x, p)).val a = some u at heu
    by_cases eq : a = t
    · subst a
      rw [FMap.val_insert_self] at heu
      obtain rfl := Option.some.inj heu
      exact (hG.safe _ _ _ ht).unfold.ret _ rfl
    · exact ho _ _ ((FMap.val_insert_of_ne _ eq _).symm.trans heu)
  | _ => exact ho

/-- Preserve per-thread posts throughout the run, including results
already moved to the outbox. The posts can increase with knowledge. -/
theorem pool_posts (hQ : ∀ t, Monotone (Q t)) (hr : RunG M sem g D σ B D' σ')
    (hG : GoodQ M sem Q D σ g) (ho : ∀ a u, σ.out.val a = some u → u ∈ Q a D) :
    GoodQ M sem Q D' σ' g ∧ ∀ a u, σ'.out.val a = some u → u ∈ Q a D' := by
  induction hr with
  | refl => exact ⟨hG, ho⟩
  | step h _ ih =>
    cases h with
    | mk _ hst hd =>
      have hs := hG.step (fun t _ _ h => hQ t h) hst (hd.mono_right Finset.subset_union_left)
      refine ih ⟨hs.fits, fun a c p ht => ?_⟩ fun a u ha => ?_
      · exact hs.safe_other (fun t _ _ h => hQ t h) Finset.subset_union_left ht (fun _ h => h)
      · exact hQ a (Finset.subset_union_left.trans Finset.subset_union_left) (step_out hG ho hst a u ha)

end SSA.RALockRegistry.Proofs

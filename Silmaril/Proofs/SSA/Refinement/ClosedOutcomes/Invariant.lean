module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Defs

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

private theorem init_corr {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (ht₀ : t₀ ∈ D) :
    Corr t₀ D (St.init (Tree.forget c)) (Cfg.closed t₀ c k) := by
  have hsup : Supports (↑D : Set 𝔸) (Tree.forget c) := Tree.forget_supports hc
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
  refine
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

theorem init (hW : NomSepAlg.W1 𝔸 W) {s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) s c k) (hsub : s ⊆ D)
    (hstart : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (hfit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) :
    Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
  have hc := hv.sup.mono (Finset.coe_subset.mpr hsub)
  have hg : supp g ⊆ D := hstart.env.supp_part (Finset.Subset.refl _) hstart.state
  refine ⟨init_corr hc hstart.id, ⟨τ, hfit⟩, ?_, fun _ fit =>
    runs_whole_closed hc fit hstart.id hg hstart.part⟩
  intro B D' σ' run
  have hr := (reach_still_iff (u := .unit) (u' := .unit)).mpr ⟨B, run⟩
  have known := Known.reach hW hr (hstart.known hc)
  exact ⟨hv.runs (Pool.Env.still X g) D .unit t₀ Tbl.nil none hsub hstart (stopOk_empty none)
    ⟨_, hfit⟩ D' σ' .unit hr, fun _ _ _ ht => (Cfg.supports_thr known.pool ht).2.1⟩

theorem of_step {t : 𝔸} {B N : Finset 𝔸} (hR : Related M sem Post t₀ g D σs w σ)
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w))
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    Related M sem Post t₀ g (D ∪ N ∪ supp w) σs' w' σ' := by
  obtain ⟨τ, hF⟩ := hR.whole
  refine ⟨hc, hw, fun hr => hR.future (.step (.mk hF hst hd) hr), fun τ' hF' => ?_⟩
  exact (hst.runs_sub hF hF').trans (Finset.union_subset
    ((hR.runs τ hF).trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (Finset.subset_union_right.trans Finset.subset_union_left))

theorem ret_only (hR : Related M sem Post t₀ g D σs w σ) {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) : t = t₀ := by
  obtain ⟨τ, hf⟩ := hR.whole
  have r := hR.future (RunG.single (.mk hf (.ret ht) (Finset.disjoint_empty_left _)))
  exact (r.1.out t x p (FMap.val_insert_self ..)).1

end Proofs
end SSA.Refinement.ClosedOutcomes

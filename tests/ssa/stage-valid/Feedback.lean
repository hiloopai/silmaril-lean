module

import Silmaril.SSA.StageValid.Feedback.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import all tests.ssa.«stage-valid».Fork
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Suffix

/-! Re-enter after a valid public round forks and returns feedback.
The child can allocate before the infinite marked suffix begins.
Neel Krishnaswami's standard SC heap, with StageLink's quiet observer. -/

namespace SSA.Pool.StageValid.Client.Fork

open SSA.Pool.StageLink.Binding
open SSA.Pool.StageLink.Binding renaming body → original
open SSA.Pool.StageLink (Apart Rs)

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev publicBody (_ : Unit) := launch child

private theorem hyp : UnifHypR M Std.Fml.sem J post ∅ original publicBody read := by
  have h := laws.back
  refine ⟨h.w1, h.pers, h.equiv, h.noInv, h.semEq, ?_, fun _ _ _ => Set.Subset.rfl,
    hc, fun π hπ _ => launchSup fixed π hπ, ht, ?_, ?_, fun _ _ _ _ => True.intro⟩
  · exact fun _ _ sub _ mem => ⟨mem.1, mem.2.trans sub⟩
  · intro K a p _ ha _
    exact ValidRuns.ret (fun π hπ =>
      (hc π (by simp) a).trans (congrArg original (Tree.supports_ret_iff.mp ha π hπ)))
      (fun _ _ => True.intro)
  · exact fun K _ p _ _ _ => round K p

private theorem init : Valid M Std.Fml.sem L (fun K => sumPost Set.univ (post K))
    (fun _ => ∅) 0 (entry child) := by
  have v := hyp.hc' D () emp (Finset.empty_subset _) (fun π _ => Tree.smul_ret π _) (Set.mem_univ _)
  exact v.valid hyp.hW subset_rfl start (stopOk_empty _) ⟨_, part.symm ▸ fits child⟩

private theorem quiet : L.move (.inl last) ∅ ∅ .quiet true (.inl last) := by
  have mark : lib.move old ∅ ∅ .quiet true old :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ h => nomatch h) rfl pre.libProd, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, prod, _⟩ := LzThr.cont_start follow
  refine ⟨.inr (.inr ⟨.quiet, .quiet, .env mark (fun _ h => nomatch h) rfl prod,
    rfl, rfl, rfl, rfl, ?_, rfl⟩), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
    Finset.empty_subset _, fun _ _ h => nomatch h⟩
  change last.seen = last.seen ∪ ∅ ∪ ∅
  rw [Finset.union_empty, Finset.union_empty]

/-- A single schedule takes the child's heap step and then marks forever. -/
theorem markedAllocation :
    ∃ v r, (sys M Std.Fml.sem L).step (taken child) v ∧ v.2.1.pool.val 1 = some (⊥, r) ∧
      (sys M Std.Fml.sem L).Inf v := by
  obtain ⟨hr, _, ⟨v, r, step, peer⟩, _⟩ := survivingChild
  have path := hr.tail (.inl step)
  have known := Known.reach Heap.w1 path (start.known (round D emp).sup)
  obtain ⟨w, hw⟩ := (init.reach path).here.1.fits
  have same : v.2.2 = .inl last := by cases step; rfl
  have m : (sys M Std.Fml.sem L).move v true (v.1 ∪ ∅ ∪ supp w.1, v.2.1, v.2.2) :=
    EMove.mk hw (same.symm ▸ quiet) (.quiet rfl) ⟨_, hw⟩ (Finset.disjoint_empty_left _)
  rw [Finset.union_empty, Finset.union_eq_left.mpr (known.supp_whole hw)] at m
  refine ⟨v, r, step, peer, (· = v), rfl, ?_⟩
  intro z he
  subst z
  exact ⟨v, v, .refl _, m, rfl⟩

/-- The principal re-enters with the handle of thread 1. The reservation
and observer are chosen before the avoidance set. All four entries are valid. -/
theorem validFeedback :
    ∃ (K : Finset ℕ) (q : lib.Q), names ∪ make ⊆ K ∧
      ∀ av : Finset ℕ, ∃ (a : ℕ) (j : Finset ℕ), Disjoint j (av ∪ K) ∧
        Infs M Std.Fml.sem lib (K ∪ j) (Cfg.one (rest child).toTbl 0 (Tree.dagger original a) handle none) q ∧
        StageValid.Entries M Std.Fml.sem E ∅ (Rs ∅ J original read) F J post original publicBody read
          (K ∪ j) (rest child).toTbl 0 a handle none q (K ∪ j) := by
  have h := beforeCollection (round D emp).sup
  have rt := returnedHandle child
  obtain ⟨w, hw⟩ := (init.reach rt).here.1.fits
  have f : FitsAt Std.Fml.sem (out child) emp w := part ▸ hw
  have apart : Apart (out child) old := by
    change Disjoint _ ((∅ : Finset ℕ) ∪ ∅ ∪ ∅)
    simp
  obtain ⟨_, _, step, _, inf⟩ := markedAllocation
  have suffix : Infs M Std.Fml.sem L (names ∪ make ∪ supp w.1) (rest child) (.inl last) := by
    rw [reserved h f]
    exact Sys.Inf.of_reach (.single (.inl step)) inf
  obtain ⟨_, _, K, q, sub, _, all⟩ := StageValid.feedback hyp subset_rfl hj laws.back
    h apart f follow (takeHandle child) (by decide) init rt suffix
  refine ⟨K, q, Finset.subset_union_left.trans sub, fun av => ?_⟩
  obtain ⟨a, j, hd, _, _, _, run, _, _, _, _, validNext⟩ := all av
  exact ⟨a, j, hd, run, validNext⟩

end
end SSA.Pool.StageValid.Client.Fork

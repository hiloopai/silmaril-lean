module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
public import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Send
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildValidity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start

/-!
# A reachable pair of threads with a lock share in the child

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Designated.Ref
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 Body)
open SplitJoin (emptyPost)
open Child

theorem valid_entry (s : Stage) : ValidRuns (model ℕ).Mt (thr ℕ).sem
    (Machine.namesPost ∅) (fun _ => ∅) names (Tree.dagger target (.inl s)) (share false) := by
  have w := Heap.w1 (𝔸 := ℕ)
  exact ValidRuns.dagger w (Model.mt_persAct localActD16 w) (Model.mt_equivariant equivariantD16)
    (Model.mt_noInvent noInventD16 w) (thr ℕ).sem_smul (fun _ _ h => monotone_namesPost _ h)
    square.right square.valid' subset_rfl (supports_ret_selfD16 fun _ _ => rfl) ⟨rfl, start.part⟩

private abbrev own := hdl (Heap ℕ) 3 emptyPost
private abbrev raised (s : Stage) :=
  ((((entry s).setThr 3 (run s) (share false)).withTbl (table.thIns 3 (emptyPost, .running))).setThr
    2 (detach 3 (run (.spend 0))) own).setTok 3 emptyPost
private abbrev both (s : Stage) := ((raised s).withTbl ((raised s).toTbl.thDel 3)).setThr 2 (run (.spend 0)) emp

private theorem restore : (table.thIns 3 (emptyPost, .running)).thDel 3 = table := by
  have e : (table.th.insert 3 (emptyPost, .running)).erase 3 = table.th := by
    rw [fmap_erase_insert_self]
    apply FMap.ext_val
    funext j
    by_cases h : j = 3
    · subst j; rw [FMap.val_erase_self]; rfl
    · rw [FMap.val_erase_of_ne _ h]
  exact congrArg (Tbl.mk table.lk) e

private theorem setup (s : Stage) :
    ∃ K, system.SReach (names, entry s, .wait) (K, both s, .wait) ∧
      Fits (thr ℕ).sem (both s) (share false) := by
  obtain ⟨z, fit⟩ : Fits (thr ℕ).sem (entry s) (share false) := fits_one_iff.mp fits
  have known := start.known (valid_entry s).sup
  have prod := Cfg.supports_prod known.pool (supports_iff_supp.mpr start.part) fit.prod
  have fresh : 3 ∉ z.2.2.2.dom := by
    have sub := supp_subset (t := names) (fun π fix => congrArg (·.2.2.2) (prod π fix))
    exact fun h => (by simp [names] : 3 ∉ names) (sub (FMap.dom_subset_supp _ h))
  have ht : (entry s).pool.val 2 = some (launch (fun _ => run (.spend 0)) (run s), share false) := by
    rw [entry, target, spawn]
    exact FMap.val_single_self _ _
  have first : Step (model ℕ).Mt (thr ℕ).sem (entry s) (share false) 2 {3} {3} (raised s) := by
    refine Step.fork ht (_root_.SSA.Std.precise pre) (pre_sem.mpr rfl) (join_emp _) ?_
      (Finset.notMem_empty _) (.fork _ _ rfl (join_comm (join_emp _))) fit.prod fresh
    simp [entry, Cfg.one]
  have st : system.step (names, entry s, .wait) (names ∪ {3} ∪ supp z.1, raised s, .wait) := by
    refine EStep.mk (part := observer.part) (q := .wait) fit first ?_
    rw [Finset.union_eq_left.mpr (known.supp_whole fit)]
    simp [names]
  have release : Step (model ℕ).Mt (thr ℕ).sem (raised s) (share false) 2 ∅ ∅ (both s) := by
    have hp : (raised s).pool.val 2 = some (detach 3 (run (.spend 0)), own) := FMap.val_insert_self _ _ _
    exact Step.detach hp (.detach 3 emptyPost .running (join_comm (join_emp _))
      (fun _ h => Body.mem_sem_emp.mp h) (FMap.val_insert_self _ _ _) rfl)
  obtain ⟨y, f⟩ := first.fits ⟨_, fit⟩
  exact ⟨_, (Relation.ReflTransGen.single st).tail (.mk f release (by simp)), release.fits ⟨_, f⟩⟩

def pair (s : Stage) : Sender := ⟨both s, 3⟩

theorem pair_update (s u v : Stage) :
    ((pair s).ready u).setThr 3 (run v) (share false) = (pair s).ready v :=
  Cfg.setThr_setThr ((pair s).pool.withTbl table) ..

theorem pair_live (s u : Stage) : Live ((pair s).ready u) u := by
  refine ⟨FMap.val_insert_self _ _ _, ?_, FMap.val_insert_self _ _ _, rfl, ?_⟩
  swap
  · change insert 3 (insert 2 (insert 2 (insert 3 {2}))) = ({2, 3} : Finset ℕ)
    decide
  change (((both s).pool.insert 3 _).val 2) = _
  rw [FMap.val_insert_of_ne _ (by decide)]
  exact FMap.val_insert_self _ _ _

theorem launch_reach (s : Stage) :
    ∃ K, system.SReach (names, entry s, .wait) (K, (pair s).ready s, .wait) ∧ (pair s).Fitting := by
  obtain ⟨K, r, z, fit⟩ := setup s
  have ht : (both s).pool.val 3 = some (run s, share false) := by
    change ((((entry s).pool.insert 3 _).insert 2 _).insert 2 _).val 3 = _
    rw [FMap.val_insert_of_ne _ (by decide), FMap.val_insert_of_ne _ (by decide), FMap.val_insert_self]
  have tbl : (both s).withTbl table = both s := congrArg (both s).withTbl restore.symm
  have e : (pair s).ready s = both s := by
    change ((both s).withTbl table).setThr 3 _ _ = _
    rw [tbl, Cfg.setThr_self ht]
  refine ⟨K, e.symm ▸ r, z, ?_⟩
  change FitsAt _ (((both s).withTbl table).setThr 3 _ _) _ z
  rw [tbl]
  exact (fitsAt_setThr_tree ht).mpr fit

end Proofs
end
end SSA.Designated.SC.Std.LockBudget

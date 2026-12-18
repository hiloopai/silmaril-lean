module

import Silmaril.SSA.KrishnaswamiSplitTransitions.Thms
import all tests.ssa.«split-s3».Cases
import all tests.ssa.«forward-guard».Return
import all tests.ssa.«unif-forward».Examples
import all tests.ssa.«lazy-back-start».Examples

/-! Independent Silmaril clients on Neel Krishnaswami’s standard heap.
Use the fixtures from the return, continuation and split-relation tests.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vf590ad4c.SC.Pool.Combined
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty)
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open _root_.SSA.V4e6bef02.SC.Pool.Examples
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open Tests (observer lazyEntry entryStrong fixedKey realDup lazyDup pairs historicalDuplicate noWeak)

/-- The predecessor admits two predictions at the same stand-in in these
constructed states. The latest weak relation rules them out. No reachability is claimed. -/
theorem repeatedStandIn :
    V3d458426.SC.Pool.FwdAt M sem E owns ∅ Rs F id next 1 pairs ⟨∅⟩ x realDup lazyDup ∧
    ¬ FwdAtW M sem E owns ∅ Rs F id next 1 pairs ⟨∅⟩ x realDup lazyDup := by
  refine ⟨?_, noWeak⟩
  have old := historicalDuplicate
  exact { fixedKey.previous with
    proph := old.proph
    every := old.every
    rest := old.rest
    tbl := old.tbl }

/-- The actual return is matched in one step, with the same environment,
thread name and pending result. -/
theorem matchedReturn :
    (sys M sem realEnv).step realState returned ∧
    ∃ (θ : FinPerm ℕ) (gh : SSA.V4648594c.SC.Pool.BkGh ℕ) (l : LazyReach.State S observer),
      (sys M sem observer).step lazyEntry l ∧ l.2.2 = lazyEntry.2.2 ∧ θ 3 = 3 ∧
      l.2.1.out.val 3 = some ((), emp) ∧ FwdAt M sem E owns ∅ Rs F id next θ [] gh beginRest returned l := by
  have copy : SSA.V79f482db.SC.Pool.CopyKept 1 [] beginRest source reported := by
    constructor <;> intro a ha <;> exact (Finset.notMem_empty a ha).elim
  have safe : SSA.V2a3fbcd1.SC.Pool.SafeActs M source := by
    intro t k v κ p ht
    by_cases h : t = 3 <;> simp [source, Cfg.one, h] at ht
    exact (Tree.ret_ne_node _ _ _ ht.1).elim
  obtain ⟨θ, gh, l, step, same, fixes, rel⟩ :=
    fwdStepOk E fz owns ∅ Rs F id next good laws 1 [] ⟨∅⟩ beginRest realState returned lazyEntry
      entryStrong bothReturn.1 copy safe (fun h => (h rfl).elim)
  have fix : θ 3 = 3 := fixes 3 (by decide) (by decide)
  refine ⟨bothReturn.1, θ, gh, l, step, same, fix, ?_, rel⟩
  have out := rel.round.out (θ 3)
  rw [Cfg.smul_out, FMap.smul_val, FinPerm.inv_apply_self, fix] at out
  simpa [returned, reported, Cfg.putOut, NomSepAlg.smul_emp] using out

/-- Match the step and continuation in the strengthened relation. The same endpoint
and the same witnesses then satisfy the earlier relation. -/
theorem occupiedBoth :
    (sys M sem realEnv).step realState returned ∧
    (sys M sem realEnv).move returned false finalState ∧ resumed.pool ≠ FMap.empty ∧
    ∃ (l s last : LazyReach.State S observer), ∃ θ predictions gh x,
      (sys M sem observer).step lazyEntry l ∧ (sys M sem observer).move l false s ∧
      Relation.ReflTransGen (fun a b => (sys M sem observer).move a false b) s last ∧
      FwdAt M sem E owns ∅ Rs F id next θ predictions gh x finalState last ∧
      SSA.V3d458426.SC.Pool.FwdAt M sem E owns ∅ Rs F id next θ predictions gh x finalState last := by
  obtain ⟨hr, π, gh, l, step, _, _, _, rel⟩ := matchedReturn
  have alive : resumed.pool ≠ FMap.empty := by
    intro h
    have atThree := congrArg (fun m : FMap ℕ _ => m.val 3) h
    simp [resumed, Cfg.setThr, Cfg.putTok] at atThree
  have mv : Move sem reported emp label cleared emp :=
    Move.cont (by simp [reported, Cfg.putOut]) (join_emp emp) (join_emp emp)
  have noOut : cleared.out = FMap.empty := by
    change ((FMap.empty.insert 3 ((), emp)).erase 3 : FMap ℕ (Unit × R)) = FMap.empty
    apply FMap.ext_val
    funext t
    by_cases h : t = 3 <;> simp [h]
  obtain ⟨θ, ps, gh', x, s, last, hm, tail, _, h⟩ :=
    fwdMoveContOk E fz owns ∅ Rs F id next good laws π [] gh beginRest
      (enlarged D) reported cleared realState.2.2 finalState.2.2 ∅ ∅ 3 () emp none emp l false
      rel fit.1 resume (by simp) mv ⟨emp, fit.2⟩ (Finset.disjoint_empty_left _)
      (fun _ _ _ => Finset.disjoint_empty_right _) (fun _ _ _ _ => trivial) rfl
      (fun _ => alive) (fun _ => noOut)
  refine ⟨hr, collect.1, alive, l, s, last, θ, ps, gh', x, step, hm, tail, h, ?_⟩
  fail_if_success exact h
  exact h.previous

/-- The previous stop theorem still needs the gap premise. Applying the
private-stop result directly cannot prove that earlier obligation. -/
theorem oldStop (gap : V3d458426.SC.Pool.FtsGapOk M sem E fz owns ∅ Rs F id next good) :
    V3d458426.SC.Pool.FwdThrStopOk M sem E fz owns ∅ Rs F id next good := by
  fail_if_success exact fwdThrStopOk E fz owns ∅ Rs F id next good
  exact V3d458426.SC.Pool.fwdThrStopOk E fz owns ∅ Rs F id next good gap

end

end SSA.Vf590ad4c.SC.Pool.Combined

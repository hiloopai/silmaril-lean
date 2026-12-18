module

import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdCont.Thms
import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStart.Thms
import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStep.Thms
import all tests.ssa.«forward-step».Return
import all tests.ssa.«forward-threads».Boundary

/-! A Silmaril client of Neel Krishnaswami's revised S3 on his standard heap.
A return followed by collection reaches an occupied rest in *both* editions.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V3d458426.SC.Pool.ForwardClients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open _root_.SSA.V4e6bef02.SC.Pool.Examples
open _root_.SSA.V15c66f83.SC.Pool.Examples (first target)
open _root_.SSA.Ve2a996fe.SC.Pool (PreStart)
open scoped ProdAlg

noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

private theorem relatedEntry : FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest realState first := by
  have known := V15c66f83.SC.Pool.Examples.start.knownL
  have entry : PreStart M sem E ∅ Rs F D source emp old D := { pre with known := known }
  exact fwdStartOk E owns ∅ Rs F id next D source source emp old D round rfl entry known
    entry.libConf entry.tkFree entry.gFree (Finset.disjoint_empty_right _)
    (fun _ _ => Finset.disjoint_empty_right _) (Finset.empty_subset _)
    ⟨emp, fitsAt_one (join_emp emp)⟩ rfl knownReal

/-- Match the step and continuation in the strengthened relation. The same endpoint
and the same witnesses then satisfy the earlier relation. -/
theorem occupiedBoth :
    (sys M sem realEnv).step realState returned ∧
    (sys M sem realEnv).move returned false finalState ∧ resumed.pool ≠ FMap.empty ∧
    ∃ (l s last : LazyReach.State S target), ∃ θ predictions gh x,
      (sys M sem target).step first l ∧ (sys M sem target).move l false s ∧
      Relation.ReflTransGen (fun a b => (sys M sem target).move a false b) s last ∧
      FwdAt M sem E owns ∅ Rs F id next θ predictions gh x finalState last ∧
      SSA.V96c4f21a.SC.Pool.FwdAt M sem E owns ∅ Rs F id next θ predictions gh x finalState last := by
  have copy : SSA.V79f482db.SC.Pool.CopyKept 1 [] beginRest source reported := by
    constructor <;> intro a ha <;> exact (Finset.notMem_empty a ha).elim
  have safe : SSA.V2a3fbcd1.SC.Pool.SafeActs M source := by
    intro t k v κ p ht
    by_cases h : t = 3 <;> simp [source, Cfg.one, h] at ht
    exact (Tree.ret_ne_node _ _ _ ht.1).elim
  obtain ⟨π, gh, l, step, _, _, rel⟩ :=
    fwdStepOk E fz owns ∅ Rs F id next good laws 1 [] ⟨∅⟩ beginRest realState returned first
      relatedEntry bothReturn.1 copy safe (fun h => (h rfl).elim)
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
  exact ⟨bothReturn.1, collect.1, alive, l, s, last, θ, ps, gh', x, step, hm, tail, h, (state_iff.mp h).1⟩

end

end SSA.V3d458426.SC.Pool.ForwardClients

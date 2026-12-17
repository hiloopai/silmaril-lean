module

import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStep.Thms
import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdStart.Thms
import all tests.ssa.«forward-guard».Return

/-! A real round with one returning thread on Neel Krishnaswami's SC
standard heap. The lazy step is obtained from the general theorem.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V15c66f83.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open _root_.SSA.V4e6bef02.SC.Pool.Examples
open _root_.SSA.Ve2a996fe.SC.Pool (FwdAt PreStart fwdStartOk)
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev target := SSA.Ve2a996fe.SC.Pool.Env.lazyOf M sem E ∅ Rs F
abbrev first : LazyReach.State S target := (D, source, Sum.inl beginRest)

/-- Rebuild the part of the entry certificate that refers to the observer. -/
private theorem start : FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest realState first := by
  have h := laws.back
  have lib : liberal.Named ∅ :=
    SSA.SC.Pool.Env.Named.liberal h.w1 h.pers h.equiv h.noInv h.semEq h.named laws.fEq
  have named : target.Named ∅ :=
    SSA.Ve2a996fe.SC.Pool.Env.Named.lazy h.w1 h.pers h.equiv h.noInv h.semEq
      (fun _ _ _ _ _ _ => trivial) lib (fun _ _ _ hp => hp) (fun _ _ _ => rfl)
  have known : Known target D source first.2.2 :=
    ⟨named.mono (Finset.empty_subset _), pre.known.pool, pre.known.state⟩
  have entry : PreStart M sem E ∅ Rs F D source emp old D :=
    ⟨known, pre.seen, pre.libProd, pre.conf, pre.libConf, pre.outThr, pre.libThr, pre.libTok,
      pre.libPrivThr, pre.libOld, pre.tkFree, pre.gFree, pre.oldTok⟩
  exact fwdStartOk E owns ∅ Rs F id next D source source emp old D round rfl entry known
    entry.libConf entry.tkFree entry.gFree ⟨emp, fitsAt_one (join_emp emp)⟩ rfl knownReal

/-- The actual return is matched in one step, with the same environment,
thread name and pending result. -/
theorem matchedReturn :
    (sys M sem realEnv).step realState returned ∧
    ∃ (θ : FinPerm ℕ) (gh : SSA.V4648594c.SC.Pool.BkGh ℕ) (l : LazyReach.State S target),
      (sys M sem target).step first l ∧ l.2.2 = first.2.2 ∧ θ 3 = 3 ∧
      l.2.1.out.val 3 = some ((), emp) ∧ FwdAt M sem E owns ∅ Rs F id next θ [] gh beginRest returned l := by
  have copy : SSA.V79f482db.SC.Pool.CopyKept 1 [] beginRest source reported := by
    constructor <;> intro a ha <;> exact (Finset.notMem_empty a ha).elim
  have safe : SSA.V2a3fbcd1.SC.Pool.SafeActs M source := by
    intro t k v κ p ht
    by_cases h : t = 3 <;> simp [source, Cfg.one, h] at ht
    exact (Tree.ret_ne_node _ _ _ ht.1).elim
  obtain ⟨θ, gh, l, step, same, fixes, rel⟩ :=
    fwdStepOk E fz owns ∅ Rs F id next good laws 1 [] ⟨∅⟩ beginRest realState returned first
      start bothReturn.1 copy safe (fun h => (h rfl).elim)
  have fix : θ 3 = 3 := fixes 3 (by decide) (by decide)
  refine ⟨bothReturn.1, θ, gh, l, step, same, fix, ?_, rel⟩
  have out := rel.round.out (θ 3)
  rw [Cfg.smul_out, FMap.smul_val, FinPerm.inv_apply_self, fix] at out
  simpa [returned, reported, Cfg.putOut, NomSepAlg.smul_emp] using out

end

end SSA.V15c66f83.SC.Pool.Examples

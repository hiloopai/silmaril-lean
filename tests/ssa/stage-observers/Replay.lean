module

import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.StageDemand.Heap.Thms
import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import all tests.ssa.«stage-observers».Erasure
import all tests.ssa.«stage-observers».Fork
import all tests.ssa.«stage-observers».Singleton
import all tests.ssa.«stage-observers».Residual

/-! Exercise both reductions on Neel Krishnaswami's standard heap. -/

namespace SSA.Pool.StageObservers

open Nom SepAlg
open scoped ProdAlg

noncomputable section
namespace Lock

open SSA.Designated.SC.Std LockBudget
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- At the supported tagged input the reduced observer test suffices, even
when the fixed reservation at the observer is larger than the input's. -/
theorem testSuffices (K : Finset ℕ) (sub : D ⊆ K)
    (test : ∀ (H : Env ℕ (Heap ℕ) (thr ℕ).Fml Unit) [MulAction (FinPerm ℕ) H.Q] (q : H.Q),
      Start H K table 2 (share false) none q → Fits (thr ℕ).sem state (H.part q) →
      Noncollecting H → NeedsPrincipal (model ℕ).Mt (thr ℕ).sem H 2 (K, state, q) →
      ¬ MarksAtCutoff (model ℕ).Mt (thr ℕ).sem H K table 2 tagged input (share false) none q →
      Infs (model ℕ).Mt (thr ℕ).sem H K state q →
      Infs (model ℕ).Mt (thr ℕ).sem H K (atStage .extra) q)
    (E : Env ℕ (Heap ℕ) (thr ℕ).Fml Unit) [MulAction (FinPerm ℕ) E.Q] (q : E.Q)
    (st : Start E K table 2 (share false) none q) (fit : Fits (thr ℕ).sem state (E.part q))
    (hi : Infs (model ℕ).Mt (thr ℕ).sem E K state q) :
    Infs (model ℕ).Mt (thr ℕ).sem E K (atStage .extra) q := by
  obtain ⟨h, le, _, base, arg, mem, _⟩ := residual
  exact (infs_iff_noncollecting h le base sub arg mem).mpr test E q st fit hi

theorem filteredMarks :
    Infs (model ℕ).Mt (thr ℕ).sem (withoutCollection observer) D state .wait := by
  obtain ⟨h, _, _, base, arg, mem, st, fit, _, _, no, marks, _⟩ := residual
  exact (infs_iff_withoutCollection h base subset_rfl arg mem st fit no).mp marks

end Lock

namespace Collected

open StageDemand.Example (M E D J pool partAlg assumptions body_equiv external_inf)
attribute [local instance] partAlg

/-- The reader theorem needs no launch when the source cannot mark with
collections removed. The positive marked run here uses a collection. -/
theorem noLaunchNeeded : Infs M Std.Fml.sem E D (pool StageDemand.Example.body) (.num 0) := by
  obtain ⟨bk, h, _, inv, zero, mem, st, fit⟩ := assumptions
  have cmp : StageForward.Compare M Std.Fml.sem J ∅ StageDemand.Example.body StageDemand.Example.body id :=
    fun K a p _ _ _ => (body_equiv K a p).1
  exact loop_inf (τ := id) (a := (0 : ℕ)) h cmp (Finset.empty_subset _) inv bk subset_rfl zero mem st fit external_inf
    (fun _ _ inf => (Erasure.collected.2 inf).elim)

end Collected
end
end SSA.Pool.StageObservers

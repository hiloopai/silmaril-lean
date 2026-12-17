module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTurns
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Separation
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Word
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildStart
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start

/-!
# An explicit path leaving every orbit, with finite demands at each position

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

open Child Sys.MarkBudget

/-- Compare the same binary replies, then use the exact semantic
capacity at the resulting tree. -/
private theorem count_injective {i j : ℕ} (h : run (.count i) = run (.count j)) : i = j := by
  rw [count_eq i, count_eq j] at h
  have test : run (.trial i) = run (.trial j) := congrFun (Tree.node_inj h) (Sum.inr PUnit.unit)
  rw [trial_eq i, trial_eq j] at test
  have spend : run (.spend i) = run (.spend j) := congrFun (Tree.node_inj test) (Sum.inl PUnit.unit)
  have eq : atStage (.spend i) = atStage (.spend j) := congrArg (fun u => Cfg.one table 2 u (share false) none) spend
  have same : ∀ n, n ≤ i ↔ n ≤ j := by
    intro n
    rw [← capacity names i n, ← capacity names j n, eq]
  exact le_antisymm ((same i).mp le_rfl) ((same j).mpr le_rfl)

private theorem leaves {D : Finset ℕ} {x : ℕ → Config} (live : ∀ i, Live (x i) (.count i))
    (k : ∀ i, Known observer D (x i) .wait) (i : ℕ) :
    ∃ m, ∀ j ≥ m, ∀ π : FinPerm ℕ, π • x j ≠ x i := by
  by_contra bad
  push Not at bad
  obtain ⟨j, hits⟩ := Pool.RunLimit.repeat_fixing x i (k i).pool D bad
  obtain ⟨v, ge, π, fix, h⟩ := hits (j + 1)
  rw [(k v).pool π fix] at h
  have e := (live v).1
  rw [h, (live j).1] at e
  have := count_injective (Prod.mk.inj (Option.some.inj e)).1
  omega

variable {s : Stage}

theorem counting (mode : s = .count 0 ∨ s = .extra) : ∃ D x, Counting s D x := by
  obtain ⟨D, r, fit⟩ := launch_reach s
  let x := fun i => (pair s).ready (.count i)
  have live := fun i => pair_live s (.count i)
  have k := fun i => know_pair r (.count i)
  refine ⟨D, x, ?_, live, ?_, ?_, fun _ _ _ => uncharged rfl, ?_, ?_, leaves live k⟩
  · rcases mode with rfl | rfl
    · exact r
    · exact r.tail (turn_system (child_turn (know_pair r _) fit extra_eq false))
  · exact fun i => idle_turn (k i) (Sender.ready_fits fit _) (live i).2.1
  · exact fun i => child_turn (k i) fit (count_eq i) true
  · exact fun i => Sender.many fit D i
  · exact fun i => counting_no_infs D (live i) rfl

theorem child_not_recurrent (mode : s = .count 0 ∨ s = .extra) :
    ¬ Pool.RunLimit.RecurrentAt (model ℕ).Mt (thr ℕ).sem names (Tree.dagger target (.inl s)) (share false) := by
  intro h
  obtain ⟨D, x, run⟩ := counting mode
  have test := h observer names .wait 2 table none subset_rfl start (fits_one_iff.mp fits)
  obtain ⟨i, hits⟩ := test .wait (fun _ => D) x run.reach.reach (fun i => turn_system (run.child i))
  obtain ⟨m, gone⟩ := run.leaves i
  obtain ⟨j, ge, π, eq⟩ := hits m
  exact gone j ge π eq

end Proofs
end
end SSA.Designated.SC.Std.LockBudget

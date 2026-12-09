module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

variable {Expr Value State : Type}

/-- The slot holds a non-value. In a safe pool this is equivalent to being enabled. -/
@[expose] def Pool.Active (pool : Pool Expr Value State) (i : Nat) : Prop :=
  ∃ e, pool.threads[i]? = some (.inl e)

/-- An infinite execution presented as consecutive nonempty finite schedules. -/
structure ScheduledRun (step : Step Expr Value State) (initial : Pool Expr Value State) where
  pool : Nat → Pool Expr Value State
  schedule : Nat → List Nat
  start : pool 0 = initial
  steps : ∀ n, PoolSteps step (pool n) (schedule n) (pool (n + 1))
  nonempty : ∀ n, schedule n ≠ []

/-- The round form of weak fairness from `simulation/fairness.v:fair_div_coind`.
Each round schedules every slot active at its start. -/
@[expose] def ScheduledRun.Fair {step : Step Expr Value State} {initial : Pool Expr Value State}
    (run : ScheduledRun step initial) : Prop :=
  ∀ n i, (run.pool n).Active i → i ∈ run.schedule n

/-- Fair divergence in round form. -/
@[expose] def FairDiverges (step : Step Expr Value State) (initial : Pool Expr Value State) : Prop :=
  ∃ run : ScheduledRun step initial, run.Fair

/-- Source-only completion can be framed when the target slot already holds a value.
The source tail runs at the selected slot and retains the shared-state interpretation and
the selected pair's evidence. The unchanged slots retain their evidence through replacement. -/
@[expose] def LocalSimulation.FramedFinish {targetStep sourceStep : Step Expr Value State}
    {observe : Value → Value → Prop} (sim : LocalSimulation targetStep sourceStep observe) : Prop :=
  ∀ {target source : Pool Expr Value State} {i : Nat} {value : Value} {e : Expr},
    sim.Related target source → PoolSafe sourceStep source →
    target.threads[i]? = some (.inr value) → source.threads[i]? = some (.inl e) →
    ∃ n value' state', LocalSteps sourceStep n (.inl e) source.state (.inr value') state' ∧
      sim.stateRel target.state state' (source.threads.set i (.inr value')) ∧
      sim.threadRel i (.inr value) (.inr value')

/-- Fixed physical pools with a rank witness for each slot. The witness can
depend on the two shared states and is carried through every match. -/
structure RankedPoolSimulation (targetStep sourceStep : Step Expr Value State) where
  related : (Nat → Nat) → Pool Expr Value State → Pool Expr Value State → Prop
  aligned : ∀ {r t s}, related r t s → t.threads.length = s.threads.length
  ready : ∀ {r : Nat → Nat} {t s : Pool Expr Value State} {i : Nat} {e : Expr},
    related r t s → t.threads[i]? = some (.inl e) → Reducible targetStep t.state e
  advance : ∀ {r t s t' i}, related r t s → PoolStep targetStep t i t' →
    ∃ count r' s', PoolSteps sourceStep s (List.replicate count i) s' ∧ related r' t' s' ∧
      ∀ j, j ∉ List.replicate count i → r' j ≤ r j ∧ (j = i → r' j < r j)

/-- A target return can discharge an active source slot with a framed
finite source suffix at that same slot. -/
@[expose] def RankedPoolSimulation.Finish {targetStep sourceStep : Step Expr Value State}
    (sim : RankedPoolSimulation targetStep sourceStep) (observe : Value → Value → Prop) : Prop :=
  ∀ {r t s i v}, sim.related r t s → t.threads[i]? = some (.inr v) →
    ∃ count r' s' w, PoolSteps sourceStep s (List.replicate count i) s' ∧ sim.related r' t s' ∧
      s'.threads[i]? = some (.inr w) ∧ observe v w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

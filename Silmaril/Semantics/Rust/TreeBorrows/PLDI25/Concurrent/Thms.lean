module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

variable {Expr Value State : Type}
variable {step targetStep sourceStep : Step Expr Value State}
variable {observe : Value → Value → Prop}

/-- A no-fork local run lifts to a pool run scheduling only that thread. -/
theorem LocalSteps.toPool {n i : Nat} {first last : Thread Expr Value} {state : State}
    {pool : Pool Expr Value State} (lookup : pool.threads[i]? = some first)
    (run : LocalSteps step n first pool.state last state) :
    PoolSteps step pool (List.replicate n i) (pool.replace i last state) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.local_to_pool lookup run

/-- Finite no-fork fragment of `simulation/adequacy.v:msim_steps`.
Match an arbitrary finite target schedule while preserving the pool relation. -/
theorem LocalSimulation.matchPoolSteps (sim : LocalSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {schedule : List Nat}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target schedule last) :
    ∃ schedule' last', PoolSteps sourceStep source schedule' last' ∧ sim.Related last last' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.match_pool_steps sim related safe run

/-- Under source pool safety, every reachable target thread can step or is a value. -/
theorem LocalSimulation.targetSafe (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source) :
    PoolSafe targetStep target :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.target_safe sim related safe

/-- Finite single-slot observation, following `simulation/adequacy.v:msim_return`.
After matching the target schedule, the source may need to finish the selected thread. -/
theorem LocalSimulation.matchReturn (sim : LocalSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {schedule : List Nat} {i : Nat}
    {value : Value} (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target schedule last) (result : last.threads[i]? = some (.inr value)) :
    ∃ schedule' last' value', PoolSteps sourceStep source schedule' last' ∧
      last'.threads[i]? = some (.inr value') ∧ observe value value' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.match_return sim related safe run result

/-- The finite safety and main-thread return cases from `simulation/behavior.v`,
with the reachable source UB alternative made explicit. -/
theorem LocalSimulation.targetSafeAndMatchReturnsOrSourceUB
    (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.Related target source) :
    ReachableUB sourceStep source ∨
      (PoolSafe targetStep target ∧
        ∀ {schedule : List Nat} {last : Pool Expr Value State} {value : Value},
          PoolSteps targetStep target schedule last → last.threads[0]? = some (.inr value) →
          ∃ schedule' last' value', PoolSteps sourceStep source schedule' last' ∧
            last'.threads[0]? = some (.inr value') ∧ observe value value') :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.target_safe_and_match_returns_or_source_ub
    sim related

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

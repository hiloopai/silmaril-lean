module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

variable {Expr Value State : Type}
variable {targetStep sourceStep : Step Expr Value State}
variable {observe : Value → Value → Prop}

/-- Infinite target execution yields infinite source execution. Across an empty
source match the sum of the finitely many slot ranks strictly decreases. -/
theorem LocalSimulation.matchDivergence (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.Related target source)
    (safe : PoolSafe sourceStep source) (run : ScheduledRun targetStep target) :
    Nonempty (ScheduledRun sourceStep source) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.match_divergence sim related safe run

/-- The fixed-pool, round-based case of `simulation/adequacy.v:msim_fair_divergence`.
Every active source slot either gets selected in a matching run or can finish
under a framed source-only update once its target peer has returned. -/
theorem LocalSimulation.matchFairDivergence (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (diverges : FairDiverges targetStep target) : FairDiverges sourceStep source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.match_fair_divergence
    sim finish related safe diverges

/-- Closed no-fork pool adequacy in the orientation of `simulation/behavior.v:prog_ref`.
From a safe source, transfer target fair divergence, match main-thread observations
and establish safety under every finite target schedule. -/
theorem LocalSimulation.schedulerAdequacy (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source) :
    (FairDiverges targetStep target → FairDiverges sourceStep source) ∧
    (∀ {schedule : List Nat} {last : Pool Expr Value State} {value : Value},
      PoolSteps targetStep target schedule last → last.threads[0]? = some (.inr value) →
      ∃ schedule' last' value', PoolSteps sourceStep source schedule' last' ∧
        last'.threads[0]? = some (.inr value') ∧ observe value value') ∧
    PoolSafe targetStep target :=
  ⟨sim.matchFairDivergence finish related safe, sim.matchReturn related safe,
    sim.targetSafe related safe⟩

/-- Match a finite target schedule and retain rank bounds on every omitted source slot. -/
theorem RankedPoolSimulation.matchPoolSteps (sim : RankedPoolSimulation targetStep sourceStep)
    {r : Nat → Nat} {target source last : Pool Expr Value State} {is : List Nat}
    (related : sim.related r target source)
    (run : PoolSteps targetStep target is last) :
    ∃ js r' last', PoolSteps sourceStep source js last' ∧ sim.related r' last last' ∧
      ∀ j, j ∉ js → r' j ≤ r j ∧ (j ∈ is → r' j < r j) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.ranked_steps sim related run

/-- The fixed-pool fair scheduler with state-dependent rank witnesses. -/
theorem RankedPoolSimulation.matchFairDivergence (sim : RankedPoolSimulation targetStep sourceStep)
    (finish : sim.Finish observe) {r : Nat → Nat} {target source : Pool Expr Value State}
    (related : sim.related r target source)
    (diverges : FairDiverges targetStep target) : FairDiverges sourceStep source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.ranked_fair_divergence sim finish related diverges

/-- Every running slot in a reachable target pool can step. -/
theorem RankedPoolSimulation.targetSafe (sim : RankedPoolSimulation targetStep sourceStep)
    {r : Nat → Nat} {target source : Pool Expr Value State} (related : sim.related r target source)
    : PoolSafe targetStep target :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.ranked_safe sim related

/-- Observe a target return by completing the actual selected source slot. -/
theorem RankedPoolSimulation.matchReturn (sim : RankedPoolSimulation targetStep sourceStep) (finish : sim.Finish observe)
    {r : Nat → Nat} {target source last : Pool Expr Value State} {is : List Nat} {i : Nat} {v : Value}
    (related : sim.related r target source)
    (trace : PoolSteps targetStep target is last) (result : last.threads[i]? = some (.inr v)) :
    ∃ js last' w, PoolSteps sourceStep source js last' ∧
      last'.threads[i]? = some (.inr w) ∧ observe v w :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.ranked_return sim finish related trace result

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

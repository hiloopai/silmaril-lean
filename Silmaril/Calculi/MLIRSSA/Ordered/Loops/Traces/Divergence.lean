module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.System
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Divergence

/-! # Infinite raw executions and divergence of the λ_iter tree -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D} {b : Row V} {g : Scope V}

theorem div_iff (q : Config M b) : (system M b).Div (denote q) ↔ InfiniteTrace Moves q :=
  Proofs.div_iff q

/-- A path can go silent after a finite prefix, or complete infinitely
many effects. With nondeterministic replies both paths may exist. -/
theorem div_cases (t : Behavior M b) :
    (system M b).Div t ↔ (∃ es, treeObserves t (.after es .silent)) ∨
      ∃ es, treeObserves t (.forever es) :=
  Proofs.div_cases t

theorem infinite_iff (q : Config M b) :
    InfiniteTrace Moves q ↔ (∃ es, observes q (.after es .silent)) ∨ ∃ es, observes q (.forever es) := by
  rw [← div_iff, div_cases]
  simp only [observes_iff]

/-- Divergence is preserved and reflected before hiding any internal
MLIR step. There is no fairness or progress hypothesis. -/
theorem lower_div_iff (M : Model D) (c : Code D g b) (env : Env M g) (s : M.State) :
    (system M b).Div (target M (lower c) env s) ↔ InfiniteTrace Moves (start M c env s) := by
  rw [lower_start, div_iff]

end Silmaril.MLIRSSA.Ordered.Loops.Traces

module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk

/-! # Checks on the computed bound, parent stride and loop backedge -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk

open Traces (Observation start target observes treeObserves)

/-- Each comparison reads the same arm-local bound. The cursor and
operation count both change. -/
theorem visits :
    observes (start counted (close program) (input counted (args 10 3 2 true)) (0 : Nat)) expected :=
  Proofs.visits

theorem trace_iff (o : Observation counted (row Outputs)) :
    treeObserves (target counted (lower program) (input counted (args 10 3 2 true)) (0 : Nat)) o ↔
      o = expected :=
  Traces.deterministic_iff visits o

theorem wrong_trace_iff (o : Observation counted (row Outputs)) :
    treeObserves (target counted (lower wrong) (input counted (args 10 3 2 true)) (0 : Nat)) o ↔
      o = premature :=
  Traces.deterministic_iff Proofs.stops_early o

/-- A same-width substitution survives the type checker but fails
ordered validation at a concrete input. -/
theorem rejected : ¬ SSA.Eqv (lower wrong) (lower program) :=
  Proofs.rejected

/-- Changing only the parent stride can prevent the loop from returning. -/
theorem diverges : program.Diverges arith (args 10 3 0 true) :=
  Proofs.diverges

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk

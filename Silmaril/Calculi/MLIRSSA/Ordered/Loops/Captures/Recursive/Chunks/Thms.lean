module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Defs
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Thms
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Depth
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks

/-! # Equal results can conceal an incorrect nested capture -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks

open Traces (target treeObserves)

theorem depth : program.depth = 2 := rfl

/-- Separation of syntax, without ruling out simulation by flattening. -/
theorem outside (q : Silmaril.MLIR.SCF.IfWhile.Program Walk.Op Inputs Byte) : program ≠ embed q := by
  intro h
  have := depth_embed q
  rw [← h, depth] at this; omega

theorem trace_iff (alt : Bool) (o : Traces.Observation model (row Byte)) :
    treeObserves (target model (lower (walk alt)) (input model exampleInput) ()) o ↔ o = observed alt :=
  Proofs.trace_iff alt o

/-- Both programs give the same singleton finite relation at this input. -/
theorem outcome (alt : Bool) :
    (interpretation model).interp (lower (walk alt)) (.unit, (input model exampleInput, ())) =
      {answer Walk.arith (byte 13)} :=
  Proofs.outcome alt

/-- The same input refutes the universally quantified MLIR equation. -/
theorem rejected : ¬ (Indexed.equation program wrong).Holds (Indexed.model model) :=
  Proofs.rejected

theorem inequivalent : ¬ SSA.Eqv (lower program) (lower wrong) :=
  fun h => rejected (Indexed.holds_of_eqv _ _ _ h)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks

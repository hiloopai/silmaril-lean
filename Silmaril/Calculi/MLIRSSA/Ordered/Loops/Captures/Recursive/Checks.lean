module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms
meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Defs
meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Read

/-! # Run a recursive SCF program through the isolated indexed syntax -/

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Chunks (args Byte Inputs walk)
open Walk (counted counter)

/-- Report the returned byte and call count. Budget exhaustion is
inconclusive. This deterministic handler cannot fault. -/
private def sample : Nat → Traces.Config counted (row Byte) → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, q =>
    match Traces.poll 16 q with
    | .inl (.ask a k) => sample n (k (Traces.respond counter a))
    | .inl (.done (.inr (ys, s))) => some ((word counted ys).toNat, s)
    | _ => none

private def run (alt : Bool) (x : Silmaril.MLIR.Arith.Env Inputs) :=
  let c := Indexed.decodeObserved (Indexed.observe (walk alt))
  sample 20 (Traces.start counted (close c) (input counted x) (0 : Nat))

#guard run false (args 10 3 2 1 true) == some (13, 16)
#guard run true (args 10 3 2 1 true) == some (13, 12)
#guard run false (args 10 3 2 1 false) == some (10, 0)
#guard run false (args 10 0 2 1 true) == some (10, 2)
#guard run false (args 255 1 2 1 true) == some (255, 2)
#guard (run false (args 10 3 2 0 true)).isNone

example (p : Silmaril.MLIR.SCF.IfWhile.Program Walk.Op Inputs Byte) :
    Indexed.quote Chunks.program ≠ Indexed.quote (embed p) :=
  fun h => Chunks.outside p (Indexed.bodies.injective h)

example (b : SSA.Indexed.MLIR.Regions.Presentation) :
    ¬ (b.room (Indexed.signature Walk.Op)).Sat ⟨.pack (Indexed.model Chunks.model)⟩
      (b.sentences _ (Indexed.equation Chunks.program Chunks.wrong)) := by
  rw [Indexed.presented_iff, ← Indexed.satisfaction]
  exact Chunks.rejected

example (o : Traces.Observation counted (row Walk.Outputs)) :
    Traces.treeObserves (Traces.target counted (lower (embed Walk.program))
      (input counted (Walk.args 10 3 2 true)) (0 : Nat)) o ↔ o = Walk.expected := by
  erw [embed_lower]
  exact Walk.trace_iff o

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Thms
meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Defs

/-! Clients of the public capturing-region compiler. -/

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Walk

private def words : Silmaril.MLIR.Arith.Env Outputs → List Nat
  | .cons a (.cons b (.cons c .nil)) => [a.toNat, b.toNat, c.toNat]

/-- Suspend if either budget runs out. For this handler no reply faults. -/
private def sample : Nat → Traces.Config counted (row Outputs) → Option (List Nat × Nat)
  | 0, _ => none
  | n + 1, q =>
    match Traces.poll 12 q with
    | .inl (.ask a k) => sample n (k (Traces.respond counter a))
    | .inl (.done (.inr (v, s))) => some (words (unpack counted Outputs v), s)
    | _ => none

private def test (p : Silmaril.MLIR.SCF.IfWhile.Program Op Inputs Outputs)
    (base len stride : BitVec 8) (enabled : Bool) :=
  sample 8 (Traces.start counted (close p) (input counted (args base len stride enabled)) (0 : Nat))

#guard test program 10 3 2 true == some ([14, 13, 10], 6)
#guard test wrong 10 3 2 true == some ([10, 10, 10], 2)
#guard test program 10 3 2 false == some ([10, 10, 10], 0)
#guard test program 10 0 2 true == some ([10, 10, 10], 2)
#guard test program 255 1 1 true == some ([255, 0, 255], 2)
#guard (test program 10 3 0 true).isNone
#guard (program.run arith (args 10 3 2 true) 8).isNone
#guard (program.run arith (args 10 3 2 true) 9).map words == some [14, 13, 10]

example (o : Traces.Observation counted (row Outputs)) :
    Traces.treeObserves (native counted program (args 10 3 2 true) (0 : Nat)) o ↔ o = expected :=
  (lower_iff _ _ _ _ o).symm.trans (trace_iff o)

example : (Traces.system (total arith) (row Outputs)).Div
    (Traces.target (total arith) (lower program) (input (total arith) (args 10 3 0 true)) ()) :=
  (diverges_iff arith program _).2 Walk.diverges

end Silmaril.MLIRSSA.Ordered.Loops.Captures

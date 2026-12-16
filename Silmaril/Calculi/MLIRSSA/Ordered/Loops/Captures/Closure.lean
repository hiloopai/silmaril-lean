module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Syntax
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Semantics

/-! # The representation invariant on closed backedges and exits -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR

variable {O : Pure.OpSignature} (M : Model (Instr O)) {I J : List Arith.Width}
  (l : SCF.IfWhile.LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)

/-- Save captures by value, without freezing the mutable store. -/
def framePoint (p : Point M l.Payload) : Carry M (row (payload l)) :=
  (pack M ((p.1.append z).append x), p.2)

/-- Faults bypass the closure, retaining their own store. -/
def frameExit : Exit M l.Payload → Result M (row (payload l)) :=
  Sum.map id (framePoint M l x z)

end Silmaril.MLIRSSA.Ordered.Loops.Captures

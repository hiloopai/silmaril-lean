module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Execution.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Execution

/-! Exact agreement at every CF block budget. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op evalOp model)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Tail.Diamond.MLIR.CF (Label Widths siteFrame)
open Blocks (Bank)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Frame)

variable {regs : List (ValueSort Width)} {result : Width}
variable {p : Program Op regs (.data result)}

theorem Rows.runFrom_eq (rows : Rows p) (input : Env (Widths regs)) (fuel : Nat)
    (current : Frame (Label regs (.data result) 5)) :
    rows.runFrom input fuel current = (lower p).runFrom evalOp fuel input current :=
  ExecutionProofs.runFrom_eq rows input fuel current

/-- Φ-driven execution agrees with the actual emitted CF runner at every
block budget, including exhaustion. -/
theorem Rows.run_eq (rows : Rows p) (input : Env (Widths regs)) (fuel : Nat) :
    rows.run input fuel = (lower p).run evalOp fuel input :=
  ExecutionProofs.run_eq rows input fuel

/-- Dispatch and its selected feedback block consume exactly two visits
before continuing at the header with the selected post-assignment bank. -/
theorem Rows.runFrom_dispatch (rows : Rows p) (input bank : Bank (regs := regs) model) (fuel : Nat) :
    rows.runFrom (encodeValues input) (fuel + 2) (siteFrame 2 bank) =
      rows.runFrom (encodeValues input) fuel
        (siteFrame 1 ((p.feedback (bank.get p.select).down).eval model bank)) :=
  ExecutionProofs.runFrom_dispatch rows input bank fuel

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

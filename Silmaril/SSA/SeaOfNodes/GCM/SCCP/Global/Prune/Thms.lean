module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Defs
import Silmaril.SSA.SeaOfNodes.GCM.Execution.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Correctness

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Block Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Values (Facts)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}

/-- Without an exclusive arm, all syntax and slot identities are preserved. -/
theorem rewriteBlock_none {Γ : List Width} (block : Block Op Label Γ Result) :
    rewriteBlock none block = (block, id) :=
  Proofs.rewriteBlock_none block

variable [DecidableEq (Target Label)] {cfg : Cfg Op Label Input Result} {evalOp : Eval Op}
variable {blocks : List (Target Label)} {seed : Facts Input}
variable {output : Rewrite Op Label Input Result} {input : Env Input}

/-- Every reachable block has the same tagged transition after restoring the
original occurrence. In particular, a pruned jump selects the same typed edge
and evaluates its original operands. -/
theorem evalAtWithSlot_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) {count : Nat} {current : Option (Frame Label)}
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    Sum.map (restoreSlot (output.originalSlot (Execution.blockId current))) id
      (evalAtWithSlot output.cfg evalOp input current) = evalAtWithSlot cfg evalOp input current :=
  Proofs.evalAtWithSlot_eq checked covered arrival

theorem evalAt_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) {count : Nat} {current : Option (Frame Label)}
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    Execution.evalAt output.cfg evalOp input current = Execution.evalAt cfg evalOp input current :=
  Proofs.evalAt_eq checked covered arrival

/-- At every common fuel budget, both CFGs visit the same blocks and return
the same result, if any. -/
theorem runPrefix_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) (fuel : Nat) :
    Execution.runPrefix output.cfg evalOp fuel input = Execution.runPrefix cfg evalOp fuel input :=
  Proofs.runPrefix_eq checked covered fuel

theorem run_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) (fuel : Nat) :
    output.cfg.run evalOp fuel input = cfg.run evalOp fuel input := by
  rw [← Execution.runPrefix_result, ← Execution.runPrefix_result (cfg := cfg),
    runPrefix_eq checked covered]

theorem returns_iff (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) (value : Env Result) :
    (∃ fuel, output.cfg.run evalOp fuel input = some value) ↔
      ∃ fuel, cfg.run evalOp fuel input = some value := by
  simp only [run_eq checked covered]

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune

module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Defs
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.Execution.Correctness

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {input : Env Input}

/-- The evaluated successor frame comes from a typed edge of the source block. -/
theorem evalAt_branch_target {current : Option (Frame Label)} {next : Frame Label}
    (taken : evalAt cfg evalOp input current = .inl next) :
    ∃ slot, (shape cfg (blockId current)).target slot = some ⟨next.argsTy, next.label⟩ :=
  Proofs.evalAt_branch_target taken

/-- Forgetting the block visits recovers the original runner at the same budget. -/
theorem runPrefix_result (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (fuel : Nat) (input : Env Input) :
    (runPrefix cfg evalOp fuel input).result = cfg.run evalOp fuel input :=
  Proofs.runPrefix_result cfg evalOp fuel input

/-- Each block evaluated in a finite concrete prefix has a structural entry path. -/
theorem reachable_of_mem_runPrefix {fuel : Nat} {b : BlockId Label}
    (visited : b ∈ (runPrefix cfg evalOp fuel input).visited) : Reachable cfg b :=
  Proofs.reachable_of_mem_runPrefix visited

end Silmaril.SSA.SeaOfNodes.GCM.Execution

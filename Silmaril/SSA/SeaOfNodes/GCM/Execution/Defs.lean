module

public import Silmaril.SSA.SeaOfNodes.GCM.Defs

/-! Concrete execution prefixes of the typed CFG used by GCM. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}

/-- The entry has no frame. A successor retains its typed label. -/
def blockId : Option (Frame Label) → BlockId Label
  | none => none
  | some frame => some ⟨frame.argsTy, frame.label⟩

/-- Evaluate one block with the same code and terminator interpreter as `Cfg.runBlock`. -/
def evalAt (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (input : Env Input) :
    Option (Frame Label) → Frame Label ⊕ Env Result
  | none => cfg.entry.eval evalOp (fun term vals => term.eval vals) input
  | some frame =>
    (cfg.block frame.label).eval evalOp (fun term vals => term.eval vals) (frame.args.append input)

structure Prefix (Label : List Width → Type) (Result : List Width) where
  /-- Blocks evaluated, in execution order, including the block that returns if any. -/
  visited : List (BlockId Label)
  /-- The return value if a return was evaluated within the block budget. -/
  result : Option (Env Result)

/-- Spend one unit of fuel on each recorded block. At zero fuel the next block
is still pending. A return ends execution even if fuel remains. -/
def runPrefixFrom (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (input : Env Input) :
    Nat → Option (Frame Label) → Prefix Label Result
  | 0, _ => ⟨[], none⟩
  | fuel + 1, current =>
    match evalAt cfg evalOp input current with
    | .inl next =>
      let rest := runPrefixFrom cfg evalOp input fuel (some next)
      ⟨blockId current :: rest.visited, rest.result⟩
    | .inr result => ⟨[blockId current], some result⟩

/-- Record the concrete blocks evaluated from the anonymous entry. -/
def runPrefix (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (fuel : Nat) (input : Env Input) : Prefix Label Result :=
  runPrefixFrom cfg evalOp input fuel none

end Silmaril.SSA.SeaOfNodes.GCM.Execution

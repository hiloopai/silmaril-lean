module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Defs

/-! Conditional-arm pruning in the pure typed CFG, with source-slot provenance. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Block Cfg Frame Terminator)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Values (Facts)
open Values.Successors (TaggedLabel)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result Γ : List Width}

/-- A conditional slot is eligible only when exactly one arm is recorded. -/
def exclusiveArm (recorded : EdgeSlot → Bool) : Option Bool :=
  match recorded .onTrue, recorded .onFalse with
  | true, false => some true
  | false, true => some false
  | _, _ => none

/-- The map is queried on slots of the emitted terminator. A pruned jump
points back to the original conditional occurrence. -/
def rewriteTerminator (arm : Option Bool) :
    Terminator Label Result Γ → Terminator Label Result Γ × (EdgeSlot → EdgeSlot)
  | .condBr test yes no =>
    match arm with
    | some true => (.br yes, fun _ => .onTrue)
    | some false => (.br no, fun _ => .onFalse)
    | none => (.condBr test yes no, id)
  | term => (term, id)

def rewriteBlock (arm : Option Bool) :
    {Δ : List Width} → Block Op Label Δ Result → Block Op Label Δ Result × (EdgeSlot → EdgeSlot)
  | _, .terminator term =>
    let (term', origin) := rewriteTerminator arm term
    (.terminator term', origin)
  | _, .letOp op operands rest =>
    let (rest', origin) := rewriteBlock arm rest
    (.letOp op operands rest', origin)

structure Rewrite (Op : OpSignature) (Label : List Width → Type) (Input Result : List Width) where
  cfg : Cfg Op Label Input Result
  /-- At each source, maps a syntactically present emitted slot to its original slot. -/
  originalSlot : BlockId Label → EdgeSlot → EdgeSlot

/-- Replay the per-occurrence decisions throughout the CFG. The checked
entry point below supplies the computed solver state. -/
def rewriteWith (cfg : Cfg Op Label Input Result) (state : State Label Input) :
    Rewrite Op Label Input Result :=
  let entry := rewriteBlock (exclusiveArm (state.recorded none)) cfg.entry
  let block := fun {args} (label : Label args) =>
    rewriteBlock (exclusiveArm (state.recorded (some ⟨args, label⟩))) (cfg.block label)
  { cfg := ⟨entry.1, fun label => (block label).1⟩
    originalSlot := fun
      | none => entry.2
      | some ⟨_, label⟩ => (block label).2 }

/-- Solve the original closed inventory once and use its occurrence records
to emit a typed CFG and its provenance. Failed inventory checks reject the pass. -/
def pruneChecked [DecidableEq (Target Label)] (cfg : Cfg Op Label Input Result)
    (evalOp : Eval Op) (blocks : List (Target Label)) (seed : Facts Input) :
    Option (Rewrite Op Label Input Result) :=
  (Solver.solveChecked cfg evalOp blocks seed).map (rewriteWith cfg)

def restoreSlot (origin : EdgeSlot → EdgeSlot) (frame : Frame (TaggedLabel Label)) :
    Frame (TaggedLabel Label) :=
  ⟨(origin frame.label.1, frame.label.2), frame.args⟩

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune

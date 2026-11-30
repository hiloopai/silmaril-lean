module

public import Silmaril.SSA.SeaOfNodes.GCM.Dominance.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Defs

/-! A finite SCCP sweep and local closure obligations for its assignments. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Values (Facts)
open Values.Successors (Packet TaggedLabel evalWithSlot joinIncoming transferBlock)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}

structure State (Label : List Width → Type) (Input : List Width) where
  marked : BlockId Label → Bool
  recorded : BlockId Label → EdgeSlot → Bool
  entryFacts : Facts Input
  arguments : (target : Target Label) → Facts target.1

instance : LE (State Label Input) where
  le a b := a.marked ≤ b.marked ∧ a.recorded ≤ b.recorded ∧
    a.entryFacts ≤ b.entryFacts ∧ a.arguments ≤ b.arguments

/-- A successor executes with its arguments followed by the original input. -/
def appendFacts : {args : List Width} → Facts args → Facts Input → Facts (args ++ Input)
  | [], _, tailFacts => tailFacts
  | _ :: _, headFacts, tailFacts =>
    Values.Successors.push (headFacts _ .here)
      (appendFacts (fun w name => headFacts w (.there name)) tailFacts)

def packetAt (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (state : State Label Input) :
    BlockId Label → EdgeSlot → Option (Packet Label)
  | none => transferBlock evalOp (state.marked none) cfg.entry state.entryFacts
  | some ⟨args, label⟩ => transferBlock evalOp (state.marked (some ⟨args, label⟩)) (cfg.block label)
      (appendFacts (state.arguments ⟨args, label⟩) state.entryFacts)

/-- Enumerate source slots by occurrence, keeping parallel arcs separate. -/
def sourceSlots (blocks : List (Target Label)) : List (BlockId Label × EdgeSlot) :=
  (NaturalLoop.vertices blocks).flatMap fun source => NaturalLoop.slots.map (fun slot => (source, slot))

def packets (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (blocks : List (Target Label))
    (state : State Label Input) : List (Option (Packet Label)) :=
  (sourceSlots blocks).map fun (source, slot) => packetAt cfg evalOp state source slot

variable [DecidableEq (Target Label)]

def goesTo (target : Target Label) : Option (Packet Label) → Bool
  | none => false
  | some packet => decide (packet.target = target)

/-- One simultaneous sweep. Values and marks outside the finite inventory are bottom. -/
def step (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (blocks : List (Target Label))
    (seed : Facts Input) (state : State Label Input) : State Label Input :=
  let incoming := packets cfg evalOp blocks state
  { marked := fun
      | none => true
      | some target => decide (target ∈ blocks) && incoming.any (goesTo target)
    recorded := fun source slot =>
      decide (source ∈ NaturalLoop.vertices blocks) && (packetAt cfg evalOp state source slot).isSome
    entryFacts := seed
    arguments := fun target => if target ∈ blocks then joinIncoming target incoming else ⊥ }

/-- Check the finite transfer obligations of a candidate assignment. Entry
input coverage is a separate premise when interpreting a concrete execution. -/
structure Closed (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (blocks : List (Target Label))
    (state : State Label Input) : Prop where
  entry : state.marked none = true
  admitted : ∀ source ∈ NaturalLoop.vertices blocks, ∀ slot packet,
    packetAt cfg evalOp state source slot = some packet →
    state.recorded source slot = true ∧ packet.target ∈ blocks ∧ state.marked (some packet.target) = true
  joined : ∀ target ∈ blocks, joinIncoming target (packets cfg evalOp blocks state) ≤ state.arguments target

/-- A finite arrival follows the supplied block evaluator for each branch.
The soundness theorems instantiate this relation with `Execution.evalAt`. -/
inductive Arrives (evaluate : Option (Frame Label) → Frame Label ⊕ Env Result) :
    Nat → Option (Frame Label) → Prop where
  | entry : Arrives evaluate 0 none
  | next {count : Nat} {current : Option (Frame Label)} {frame : Frame Label}
      (prior : Arrives evaluate count current) (taken : evaluate current = .inl frame) :
      Arrives evaluate (count + 1) (some frame)

/-- Use the same frame selection as `Execution.evalAt`, with the evaluator's
slot tag retained to distinguish parallel occurrences. -/
def evalAtWithSlot (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (input : Env Input) :
    Option (Frame Label) → Frame (TaggedLabel Label) ⊕ Env Result
  | none => evalWithSlot evalOp cfg.entry input
  | some frame => evalWithSlot evalOp (cfg.block frame.label) (frame.args.append input)

def frameTarget (frame : Frame Label) : Target Label := ⟨frame.argsTy, frame.label⟩

/-- The execution invariant proved from `Closed` and covered entry input. -/
def FrameCovered (state : State Label Input) (blocks : List (Target Label)) (input : Env Input) :
    Option (Frame Label) → Prop
  | none => state.marked none = true ∧ Values.Covers state.entryFacts input
  | some frame => frameTarget frame ∈ blocks ∧ state.marked (some (frameTarget frame)) = true ∧
      Values.Covers (state.arguments (frameTarget frame)) frame.args

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global

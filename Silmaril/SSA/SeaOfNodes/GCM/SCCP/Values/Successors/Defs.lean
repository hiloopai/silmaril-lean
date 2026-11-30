module

public import Silmaril.SSA.SeaOfNodes.GCM.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Defs

/-! Typed successor packets and incoming block-argument joins. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors

open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.CF (Block Edge Frame Terminator)
open Silmaril.MLIR.Pure (Eval Operands OpSignature i1)
open Silmaril.Semantics.Dataflow (Flat)

variable {Γ args Result : List Width} {w : Width} {Op : OpSignature}
variable {Label : List Width → Type}

/-- Extend a fact environment in the order of the concrete `Env.cons`. -/
def push (head : Fact w) (tail : Facts Γ) : Facts (w :: Γ)
  | _, .here => head
  | v, .there name => tail v name

/-- Read the arguments independently, preserving exact coordinates in a
packet even when another coordinate is overdefined. -/
def readOperands (facts : Facts Γ) : {args : List Width} → Operands Γ args → Facts args
  | [], .nil => fun _ name => nomatch name
  | _, .cons (w := v) name rest => push (facts v name) (readOperands facts rest)

structure Packet (Label : List Width → Type) where
  target : Target Label
  facts : Facts target.1

/-- The concrete frame has this packet's typed target and covered arguments. -/
def Packet.Covers (packet : Packet Label) (frame : Frame Label) : Prop :=
  ∃ env : Env packet.target.1, frame = ⟨packet.target.2, env⟩ ∧ Values.Covers packet.facts env

/-- An absent edge may be admitted later. An already admitted edge keeps its
typed destination and can only increase its argument facts. -/
def PacketLE : Option (Packet Label) → Option (Packet Label) → Prop
  | none, _ => True
  | some packet, after =>
    ∃ facts : Facts packet.target.1, after = some ⟨packet.target, facts⟩ ∧ packet.facts ≤ facts

def packetOf (facts : Facts Γ) (edge : Edge Label Γ) : Packet Label :=
  ⟨⟨edge.argsTy, edge.label⟩, readOperands facts edge.args⟩

/-- An unseen guard defers both arms. An overdefined guard admits both. -/
def guardAllows (guard : Fact i1) (arm : Bool) : Bool :=
  match guard with
  | .bottom => false
  | .constant bits => bits.getLsbD 0 == arm
  | .overdefined => true

def admit (allowed : Bool) (packet : Packet Label) : Option (Packet Label) :=
  if allowed then some packet else none

/-- Read one source occurrence. A return, an incompatible slot, or an
unmarked source contributes no packet. -/
def transferTerminator (marked : Bool) (facts : Facts Γ) :
    Terminator Label Result Γ → EdgeSlot → Option (Packet Label)
  | .br edge, .jump => admit marked (packetOf facts edge)
  | .condBr test yes _, .onTrue => admit (marked && guardAllows (facts i1 test) true) (packetOf facts yes)
  | .condBr test _ no, .onFalse => admit (marked && guardAllows (facts i1 test) false) (packetOf facts no)
  | _, _ => none

/-- Evaluate the local bindings with the shared primitive transfer before
querying the terminator occurrence. -/
def transferBlock (evalOp : Eval Op) (marked : Bool) :
    {Γ : List Width} → Block Op Label Γ Result → Facts Γ → EdgeSlot → Option (Packet Label)
  | _, .terminator term, facts => transferTerminator marked facts term
  | _, .letOp op operands rest, facts =>
    transferBlock evalOp marked rest (push (transfer evalOp op operands marked facts) facts)

abbrev TaggedLabel (Label : List Width → Type) := fun args => EdgeSlot × Label args

def tagEdge (slot : EdgeSlot) (edge : Edge Label Γ) : Edge (TaggedLabel Label) Γ :=
  ⟨(slot, edge.label), edge.args⟩

def tagTerminator : Terminator Label Result Γ → Terminator (TaggedLabel Label) Result Γ
  | .br edge => .br (tagEdge .jump edge)
  | .condBr test yes no => .condBr test (tagEdge .onTrue yes) (tagEdge .onFalse no)
  | .ret values => .ret values

def eraseSlot (frame : Frame (TaggedLabel Label)) : Frame Label := ⟨frame.label.2, frame.args⟩

/-- The concrete evaluator selects the slot by evaluating a terminator with
tagged labels. The guard and argument evaluation are the original ones. -/
def evalWithSlot (evalOp : Eval Op) (block : Block Op Label Γ Result) (env : Env Γ) :
    Frame (TaggedLabel Label) ⊕ Env Result :=
  block.eval evalOp (fun term vals => (tagTerminator term).eval vals) env

/-- Only a present packet for the exact typed destination contributes. -/
def contribution [DecidableEq (Target Label)] (target : Target Label) :
    Option (Packet Label) → Facts target.1
  | none => ⊥
  | some packet =>
    if same : packet.target = target then same ▸ packet.facts else ⊥

def joinIncoming [DecidableEq (Target Label)] (target : Target Label) :
    List (Option (Packet Label)) → Facts target.1
  | [] => ⊥
  | packet :: rest => fun v name =>
    Flat.join (contribution target packet v name) (joinIncoming target rest v name)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors

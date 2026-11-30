module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Step
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Soundness

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Silmaril.Semantics.Dataflow (Flat)
open Values (Facts)
open Values.Successors (TaggedLabel eraseSlot)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {input : Env Input}
variable {blocks : List (Target Label)} {state : State Label Input}

/-- Erasing the occurrence tag recovers the original concrete block transition. -/
theorem evalAtWithSlot_projects (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (input : Env Input)
    (current : Option (Frame Label)) :
    Sum.map eraseSlot id (evalAtWithSlot cfg evalOp input current) = Execution.evalAt cfg evalOp input current :=
  Proofs.evalAtWithSlot_projects cfg evalOp input current

variable [DecidableEq (Target Label)]

theorem step_mono (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (blocks : List (Target Label))
    (seed : Facts Input) {lhs rhs : State Label Input} (le : lhs ≤ rhs) :
    step cfg evalOp blocks seed lhs ≤ step cfg evalOp blocks seed rhs :=
  Proofs.step_mono cfg evalOp blocks seed le

/-- A post-fixpoint of the sweep has all the local closure obligations when
the supplied inventory passes the existing successor-closure check. -/
theorem closed_of_step_le (checked : Dominance.checkClosed cfg blocks = true) {seed : Facts Input}
    (post : step cfg evalOp blocks seed state ≤ state) : Closed cfg evalOp blocks state :=
  Proofs.closed_of_step_le checked post

theorem entry_covers_of_step_le {seed : Facts Input} (post : step cfg evalOp blocks seed state ≤ state)
    (covered : Values.Covers seed input) : Values.Covers state.entryFacts input :=
  fun name => Flat.covers_mono (post.2.2.1 _ name) (covered name)

/-- Every finite concrete arrival has a represented and marked destination
with covered block arguments. At entry the covered values are the input. -/
theorem arrives_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    FrameCovered state blocks input current :=
  Proofs.arrives_sound closed entry arrival

theorem arrives_sound_of_step_le (checked : Dominance.checkClosed cfg blocks = true) {seed : Facts Input}
    (post : step cfg evalOp blocks seed state ≤ state) (entry : Values.Covers seed input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    FrameCovered state blocks input current :=
  arrives_sound (closed_of_step_le checked post) (entry_covers_of_step_le post entry) arrival

/-- The exact traversed occurrence is admitted and recorded, and both its
packet and the destination's joined assignment cover the resulting frame. -/
theorem traversed_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current)
    {tagged : Frame (TaggedLabel Label)} (taken : evalAtWithSlot cfg evalOp input current = .inl tagged) :
    ∃ packet, packetAt cfg evalOp state (Execution.blockId current) tagged.label.1 = some packet ∧
      state.recorded (Execution.blockId current) tagged.label.1 = true ∧
      packet.Covers (eraseSlot tagged) ∧ FrameCovered state blocks input (some (eraseSlot tagged)) :=
  Proofs.traversed_sound closed entry arrival taken

/-- Obtain the exact slot and its soundness from an ordinary branch transition. -/
theorem evalAt_branch_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current)
    {frame : Frame Label} (taken : Execution.evalAt cfg evalOp input current = .inl frame) :
    ∃ tagged, evalAtWithSlot cfg evalOp input current = .inl tagged ∧ eraseSlot tagged = frame ∧
      ∃ packet, packetAt cfg evalOp state (Execution.blockId current) tagged.label.1 = some packet ∧
        state.recorded (Execution.blockId current) tagged.label.1 = true ∧
        packet.Covers frame ∧ FrameCovered state blocks input (some frame) :=
  Proofs.evalAt_branch_sound closed entry arrival taken

/-- Every block listed by the original fuelled prefix has a covered arrival. -/
theorem runPrefix_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {fuel : Nat} {b : BlockId Label} (member : b ∈ (Execution.runPrefix cfg evalOp fuel input).visited) :
    ∃ n frame, Arrives (Execution.evalAt cfg evalOp input) n frame ∧ Execution.blockId frame = b ∧
      FrameCovered state blocks input frame :=
  Proofs.runPrefix_sound closed entry member

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global

module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Defs
import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Step

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Proofs

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Silmaril.Semantics.Dataflow (Flat)
open Values (Facts)
open Values.Successors

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {input : Env Input}
variable {blocks : List (Target Label)} {state : State Label Input}

private theorem appendFacts_covers {args : List Width} {headFacts : Facts args} {tailFacts : Facts Input}
    {headEnv : Env args} {tailEnv : Env Input}
    (head : Values.Covers headFacts headEnv) (tail : Values.Covers tailFacts tailEnv) :
    Values.Covers (appendFacts headFacts tailFacts) (headEnv.append tailEnv) := by
  induction headEnv with
  | nil => exact tail
  | cons value rest ih =>
    intro _ name
    cases name with
    | here => exact head .here
    | there name => exact ih (fun name => head (.there name)) name

theorem evalAtWithSlot_projects (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (input : Env Input)
    (current : Option (Frame Label)) :
    Sum.map eraseSlot id (evalAtWithSlot cfg evalOp input current) = Execution.evalAt cfg evalOp input current := by
  cases current with
  | none => exact evalWithSlot_projects evalOp cfg.entry input
  | some frame => exact evalWithSlot_projects evalOp (cfg.block frame.label) (frame.args.append input)

private theorem selected_slot {current : Option (Frame Label)} {frame : Frame Label}
    (taken : Execution.evalAt cfg evalOp input current = .inl frame) :
    ∃ tagged, evalAtWithSlot cfg evalOp input current = .inl tagged ∧ eraseSlot tagged = frame := by
  have projected := (evalAtWithSlot_projects cfg evalOp input current).trans taken
  cases exactSlot : evalAtWithSlot cfg evalOp input current with
  | inr result => simp [exactSlot] at projected
  | inl tagged => exact ⟨tagged, rfl, by simpa [exactSlot] using projected⟩

private theorem represented_of_covered {current : Option (Frame Label)}
    (covered : FrameCovered state blocks input current) :
    Execution.blockId current ∈ NaturalLoop.vertices blocks := by
  cases current with
  | none => exact List.mem_cons_self
  | some frame =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨frameTarget frame, covered.1, rfl⟩)

private theorem packet_of_covered (entry : Values.Covers state.entryFacts input)
    {current : Option (Frame Label)} (covered : FrameCovered state blocks input current)
    {tagged : Frame (TaggedLabel Label)} (taken : evalAtWithSlot cfg evalOp input current = .inl tagged) :
    ∃ packet, packetAt cfg evalOp state (Execution.blockId current) tagged.label.1 = some packet ∧
      packet.Covers (eraseSlot tagged) := by
  cases current with
  | none =>
    have localSound := transferBlock_sound evalOp cfg.entry covered.2 taken
    simpa only [Execution.blockId, packetAt, covered.1] using localSound
  | some frame =>
    have scope : Values.Covers (appendFacts (state.arguments (frameTarget frame)) state.entryFacts)
        (frame.args.append input) := appendFacts_covers covered.2.2 entry
    change ∃ packet, transferBlock evalOp (state.marked (some (frameTarget frame))) (cfg.block frame.label)
        (appendFacts (state.arguments (frameTarget frame)) state.entryFacts) tagged.label.1 = some packet ∧
      packet.Covers (eraseSlot tagged)
    rw [covered.2.1]
    exact transferBlock_sound evalOp (cfg.block frame.label) scope taken

private theorem covered_target {packet : Packet Label} {frame : Frame Label} (covered : packet.Covers frame) :
    packet.target = frameTarget frame := by
  obtain ⟨env, rfl, _⟩ := covered
  rfl

variable [DecidableEq (Target Label)]

private theorem covered_step (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {current : Option (Frame Label)} (covered : FrameCovered state blocks input current)
    {tagged : Frame (TaggedLabel Label)} (taken : evalAtWithSlot cfg evalOp input current = .inl tagged) :
    ∃ packet, packetAt cfg evalOp state (Execution.blockId current) tagged.label.1 = some packet ∧
      state.recorded (Execution.blockId current) tagged.label.1 = true ∧
      packet.Covers (eraseSlot tagged) ∧ FrameCovered state blocks input (some (eraseSlot tagged)) := by
  obtain ⟨packet, sent, covers⟩ := packet_of_covered entry covered taken
  have listed := represented_of_covered covered
  obtain ⟨recorded, represented, marked⟩ := closed.admitted _ listed _ _ sent
  have member : some packet ∈ packets cfg evalOp blocks state := sent ▸ packetAt_mem_packets listed tagged.label.1
  have joined : Values.Covers (joinIncoming (frameTarget (eraseSlot tagged)) (packets cfg evalOp blocks state))
      (eraseSlot tagged).args := joinIncoming_covers member covers
  have same := covered_target covers
  rw [same] at represented marked
  exact ⟨packet, sent, recorded, covers, represented, marked, fun name =>
    Flat.covers_mono (closed.joined _ represented _ name) (joined name)⟩

theorem arrives_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    FrameCovered state blocks input current := by
  induction arrival with
  | entry => exact ⟨closed.entry, entry⟩
  | next prior taken ih =>
    obtain ⟨tagged, exactSlot, identity⟩ := selected_slot taken
    obtain ⟨_, _, _, _, covered⟩ := covered_step closed entry ih exactSlot
    exact identity ▸ covered

theorem traversed_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current)
    {tagged : Frame (TaggedLabel Label)} (taken : evalAtWithSlot cfg evalOp input current = .inl tagged) :
    ∃ packet, packetAt cfg evalOp state (Execution.blockId current) tagged.label.1 = some packet ∧
      state.recorded (Execution.blockId current) tagged.label.1 = true ∧
      packet.Covers (eraseSlot tagged) ∧ FrameCovered state blocks input (some (eraseSlot tagged)) :=
  covered_step closed entry (arrives_sound closed entry arrival) taken

theorem evalAt_branch_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {count : Nat} {current : Option (Frame Label)} (arrival : Arrives (Execution.evalAt cfg evalOp input) count current)
    {frame : Frame Label} (taken : Execution.evalAt cfg evalOp input current = .inl frame) :
    ∃ tagged, evalAtWithSlot cfg evalOp input current = .inl tagged ∧ eraseSlot tagged = frame ∧
      ∃ packet, packetAt cfg evalOp state (Execution.blockId current) tagged.label.1 = some packet ∧
        state.recorded (Execution.blockId current) tagged.label.1 = true ∧
        packet.Covers frame ∧ FrameCovered state blocks input (some frame) := by
  obtain ⟨tagged, exactSlot, identity⟩ := selected_slot taken
  obtain ⟨packet, sent, recorded, covers, covered⟩ := traversed_sound closed entry arrival exactSlot
  exact ⟨tagged, exactSlot, identity, packet, sent, recorded, identity ▸ covers, identity ▸ covered⟩

omit [DecidableEq (Target Label)] in
private theorem arrival_of_mem_runPrefixFrom {fuel count : Nat} {current : Option (Frame Label)}
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) {b : BlockId Label}
    (member : b ∈ (Execution.runPrefixFrom cfg evalOp input fuel current).visited) :
    ∃ n frame, Arrives (Execution.evalAt cfg evalOp input) n frame ∧ Execution.blockId frame = b := by
  induction fuel generalizing count current with
  | zero => exact (List.not_mem_nil member).elim
  | succ fuel ih =>
    rw [Execution.runPrefixFrom] at member
    split at member
    · rename_i next taken
      rcases List.mem_cons.mp member with atHead | atTail
      · exact ⟨count, current, arrival, atHead.symm⟩
      · exact ih (arrival.next taken) atTail
    · exact ⟨count, current, arrival, (List.mem_singleton.mp member).symm⟩

theorem runPrefix_sound (closed : Closed cfg evalOp blocks state) (entry : Values.Covers state.entryFacts input)
    {fuel : Nat} {b : BlockId Label} (member : b ∈ (Execution.runPrefix cfg evalOp fuel input).visited) :
    ∃ n frame, Arrives (Execution.evalAt cfg evalOp input) n frame ∧ Execution.blockId frame = b ∧
      FrameCovered state blocks input frame := by
  obtain ⟨n, frame, arrival, block⟩ := arrival_of_mem_runPrefixFrom .entry member
  exact ⟨n, frame, arrival, block, arrives_sound closed entry arrival⟩

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Proofs

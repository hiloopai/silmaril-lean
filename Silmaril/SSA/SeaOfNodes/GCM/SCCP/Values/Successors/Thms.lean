module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Transfer
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Join

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Block Frame Terminator)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Silmaril.Semantics.Dataflow (Flat)

variable {Γ Result : List Width} {Op : OpSignature} {Label : List Width → Type}

theorem transferTerminator_mono (term : Terminator Label Result Γ) {before after : Bool}
    {lhs rhs : Facts Γ} (marks : before ≤ after) (facts : lhs ≤ rhs) (slot : EdgeSlot) :
    PacketLE (transferTerminator before lhs term slot) (transferTerminator after rhs term slot) :=
  Proofs.transferTerminator_mono term marks facts slot

theorem transferBlock_mono (evalOp : Eval Op) (block : Block Op Label Γ Result) {before after : Bool}
    {lhs rhs : Facts Γ} (marks : before ≤ after) (facts : lhs ≤ rhs) (slot : EdgeSlot) :
    PacketLE (transferBlock evalOp before block lhs slot) (transferBlock evalOp after block rhs slot) :=
  Proofs.transferBlock_mono evalOp block marks facts slot

theorem transferBlock_unmarked (evalOp : Eval Op) (block : Block Op Label Γ Result)
    (facts : Facts Γ) (slot : EdgeSlot) : transferBlock evalOp false block facts slot = none :=
  Proofs.transferBlock_unmarked evalOp block facts slot

/-- The branch tags leave the concrete evaluator's arguments and result intact. -/
theorem evalWithSlot_projects (evalOp : Eval Op) (block : Block Op Label Γ Result) (env : Env Γ) :
    Sum.map eraseSlot id (evalWithSlot evalOp block env) = block.eval evalOp (fun term vals => term.eval vals) env :=
  Proofs.evalWithSlot_projects evalOp block env

/-- On a covered input to a marked block, the exact slot selected by the
concrete evaluator is admitted and its packet covers the successor frame. -/
theorem transferBlock_sound (evalOp : Eval Op) (block : Block Op Label Γ Result) {facts : Facts Γ}
    {env : Env Γ} (covered : Values.Covers facts env) {next : Frame (TaggedLabel Label)}
    (taken : evalWithSlot evalOp block env = .inl next) :
    ∃ packet, transferBlock evalOp true block facts next.label.1 = some packet ∧ packet.Covers (eraseSlot next) :=
  Proofs.transferBlock_sound evalOp block covered taken

/-- Recover the selected slot and covered packet from an ordinary CFG block evaluation. -/
theorem transferBlock_of_eval_branch (evalOp : Eval Op) (block : Block Op Label Γ Result) {facts : Facts Γ}
    {env : Env Γ} (covered : Values.Covers facts env) {next : Frame Label}
    (taken : block.eval evalOp (fun term vals => term.eval vals) env = .inl next) :
    ∃ tagged, evalWithSlot evalOp block env = .inl tagged ∧ eraseSlot tagged = next ∧
      ∃ packet, transferBlock evalOp true block facts tagged.label.1 = some packet ∧ packet.Covers next :=
  Proofs.transferBlock_of_eval_branch evalOp block covered taken

variable [DecidableEq (Target Label)]

theorem joinIncoming_none (target : Target Label) (incoming : List (Option (Packet Label))) :
    joinIncoming target (none :: incoming) = joinIncoming target incoming := rfl

theorem joinIncoming_other (target : Target Label) (packet : Packet Label)
    (different : packet.target ≠ target) (incoming : List (Option (Packet Label))) :
    joinIncoming target (some packet :: incoming) = joinIncoming target incoming := by
  funext v name
  simp [joinIncoming, contribution, different, Flat.join]

/-- The join can grow by refining existing contributions or admitting more edges. -/
theorem joinIncoming_mono (target : Target Label) {before after : List (Option (Packet Label))}
    (related : ∀ packet ∈ before, ∃ newer ∈ after, PacketLE packet newer) :
    joinIncoming target before ≤ joinIncoming target after :=
  Proofs.joinIncoming_mono target related

/-- Every admitted packet for this destination passes its coverage to the join. -/
theorem joinIncoming_covers {incoming : List (Option (Packet Label))} {packet : Packet Label} {next : Frame Label}
    (member : some packet ∈ incoming) (covered : packet.Covers next) :
    Values.Covers (joinIncoming ⟨next.argsTy, next.label⟩ incoming) next.args :=
  Proofs.joinIncoming_covers member covered

/-- Including the source's slot queries in the destination join covers the
actual successor's block arguments. -/
theorem joinIncoming_of_eval_branch (evalOp : Eval Op) (block : Block Op Label Γ Result) {facts : Facts Γ}
    {env : Env Γ} (covered : Values.Covers facts env) {incoming : List (Option (Packet Label))}
    (included : ∀ slot, transferBlock evalOp true block facts slot ∈ incoming) {next : Frame Label}
    (taken : block.eval evalOp (fun term vals => term.eval vals) env = .inl next) :
    Values.Covers (joinIncoming ⟨next.argsTy, next.label⟩ incoming) next.args := by
  obtain ⟨tagged, _, _, packet, admitted, cover⟩ := transferBlock_of_eval_branch evalOp block covered taken
  exact joinIncoming_covers (admitted ▸ included tagged.label.1) cover

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors

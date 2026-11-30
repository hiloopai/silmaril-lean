module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Proofs

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Block Edge Frame Terminator)
open Silmaril.MLIR.Pure (Eval Operands OpSignature i1)
open Silmaril.Semantics.Dataflow (Flat)

variable {Γ args Result : List Width} {w : Width} {Op : OpSignature}
variable {Label : List Width → Type}

private theorem push_mono {a b : Fact w} {lhs rhs : Facts Γ} (heads : a ≤ b) (tails : lhs ≤ rhs) :
    push a lhs ≤ push b rhs := by
  intro _ name
  cases name with
  | here => exact heads
  | there name => exact tails _ name

private theorem push_covers {fact : Fact w} {value : BitVec w.val} {facts : Facts Γ} {env : Env Γ}
    (head : fact.Covers value) (tail : Values.Covers facts env) :
    Values.Covers (push fact facts) (.cons value env) := by
  intro _ name
  cases name with
  | here => exact head
  | there name => exact tail name

private theorem readOperands_mono (operands : Operands Γ args) {lhs rhs : Facts Γ} (facts : lhs ≤ rhs) :
    readOperands lhs operands ≤ readOperands rhs operands := by
  induction operands with
  | nil => intro _ name; cases name
  | cons name rest ih => exact push_mono (facts _ name) ih

private theorem readOperands_covers (operands : Operands Γ args) {facts : Facts Γ} {env : Env Γ}
    (covered : Values.Covers facts env) : Values.Covers (readOperands facts operands) (operands.eval env) := by
  induction operands with
  | nil => intro _ name; cases name
  | cons name rest ih => exact push_covers (covered name) ih

private theorem guardAllows_mono (arm : Bool) {before after : Fact i1} (le : before ≤ after) :
    guardAllows before arm ≤ guardAllows after arm := by
  change Flat.le before after at le
  cases before <;> cases after <;> simp_all [Flat.le, guardAllows]

private theorem guardAllows_covers {fact : Fact i1} {value : BitVec i1.val} {arm : Bool}
    (covered : fact.Covers value) (selected : value.getLsbD 0 = arm) : guardAllows fact arm = true := by
  cases fact with
  | bottom => exact False.elim covered
  | constant word =>
    change word = value at covered
    subst word
    simp [guardAllows, selected]
  | overdefined => rfl

private theorem and_mono {a b c d : Bool} (left : a ≤ c) (right : b ≤ d) : (a && b) ≤ (c && d) :=
  Bool.le_iff_imp.mpr fun both =>
    let ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp both
    Bool.and_eq_true_iff.mpr ⟨Bool.le_iff_imp.mp left ha, Bool.le_iff_imp.mp right hb⟩

private theorem admit_packet_mono (edge : Edge Label Γ) {before after : Bool} {lhs rhs : Facts Γ}
    (marks : before ≤ after) (facts : lhs ≤ rhs) :
    PacketLE (admit before (packetOf lhs edge)) (admit after (packetOf rhs edge)) := by
  cases before with
  | false => trivial
  | true =>
    have enabled := Bool.eq_true_of_true_le marks
    subst after
    exact ⟨_, rfl, readOperands_mono edge.args facts⟩

theorem transferTerminator_mono (term : Terminator Label Result Γ) {before after : Bool}
    {lhs rhs : Facts Γ} (marks : before ≤ after) (facts : lhs ≤ rhs) (slot : EdgeSlot) :
    PacketLE (transferTerminator before lhs term slot) (transferTerminator after rhs term slot) := by
  cases term with
  | br edge => cases slot <;> first | exact admit_packet_mono edge marks facts | trivial
  | condBr test yes no =>
    cases slot with
    | jump => trivial
    | onTrue => exact admit_packet_mono yes (and_mono marks (guardAllows_mono true (facts _ test))) facts
    | onFalse => exact admit_packet_mono no (and_mono marks (guardAllows_mono false (facts _ test))) facts
  | ret values => cases slot <;> trivial

theorem transferBlock_mono (evalOp : Eval Op) (block : Block Op Label Γ Result) {before after : Bool}
    {lhs rhs : Facts Γ} (marks : before ≤ after) (facts : lhs ≤ rhs) (slot : EdgeSlot) :
    PacketLE (transferBlock evalOp before block lhs slot) (transferBlock evalOp after block rhs slot) := by
  induction block with
  | terminator term => exact transferTerminator_mono term marks facts slot
  | letOp op operands rest ih =>
    have result := Values.transfer_mono evalOp op operands
      (show (before, lhs) ≤ (after, rhs) from ⟨marks, facts⟩)
    exact ih (push_mono result facts)

theorem transferBlock_unmarked (evalOp : Eval Op) (block : Block Op Label Γ Result)
    (facts : Facts Γ) (slot : EdgeSlot) : transferBlock evalOp false block facts slot = none := by
  induction block with
  | terminator term => cases term <;> cases slot <;> rfl
  | letOp op operands rest ih => exact ih _

private theorem evalTerminator_tag_projects (term : Terminator Label Result Γ) (env : Env Γ) :
    Sum.map eraseSlot id ((tagTerminator term).eval env) = term.eval env := by
  cases term with
  | br edge => rfl
  | ret values => rfl
  | condBr test yes no =>
    cases bit : (env.get test).getLsbD 0 <;>
      simp [tagTerminator, Terminator.eval, tagEdge, Edge.eval, eraseSlot, bit]

theorem evalWithSlot_projects (evalOp : Eval Op) (block : Block Op Label Γ Result) (env : Env Γ) :
    Sum.map eraseSlot id (evalWithSlot evalOp block env) = block.eval evalOp (fun term vals => term.eval vals) env := by
  induction block with
  | terminator term => exact evalTerminator_tag_projects term env
  | letOp op operands rest ih => exact ih (.cons (evalOp op (operands.eval env)) env)

private theorem packetOf_covers (edge : Edge Label Γ) {facts : Facts Γ} {env : Env Γ}
    (covered : Values.Covers facts env) : (packetOf facts edge).Covers (edge.eval env) :=
  ⟨_, rfl, readOperands_covers edge.args covered⟩

private theorem transferTerminator_sound (term : Terminator Label Result Γ) {facts : Facts Γ} {env : Env Γ}
    (covered : Values.Covers facts env) {next : Frame (TaggedLabel Label)}
    (taken : (tagTerminator term).eval env = .inl next) :
    ∃ packet, transferTerminator true facts term next.label.1 = some packet ∧ packet.Covers (eraseSlot next) := by
  cases term with
  | br edge =>
    have identity := Sum.inl.inj taken
    subst next
    exact ⟨_, rfl, packetOf_covers edge covered⟩
  | condBr test yes no =>
    cases bit : (env.get test).getLsbD 0 with
    | false =>
      have identity : (tagEdge .onFalse no).eval env = next := by
        simpa [tagTerminator, Terminator.eval, bit] using taken
      subst next
      have allowed := guardAllows_covers (covered test) bit
      exact ⟨packetOf facts no, by simp [tagEdge, Edge.eval, transferTerminator, admit, allowed],
        packetOf_covers no covered⟩
    | true =>
      have identity : (tagEdge .onTrue yes).eval env = next := by
        simpa [tagTerminator, Terminator.eval, bit] using taken
      subst next
      have allowed := guardAllows_covers (covered test) bit
      exact ⟨packetOf facts yes, by simp [tagEdge, Edge.eval, transferTerminator, admit, allowed],
        packetOf_covers yes covered⟩
  | ret values => cases taken

theorem transferBlock_sound (evalOp : Eval Op) (block : Block Op Label Γ Result) {facts : Facts Γ}
    {env : Env Γ} (covered : Values.Covers facts env) {next : Frame (TaggedLabel Label)}
    (taken : evalWithSlot evalOp block env = .inl next) :
    ∃ packet, transferBlock evalOp true block facts next.label.1 = some packet ∧ packet.Covers (eraseSlot next) := by
  induction block with
  | terminator term => exact transferTerminator_sound term covered taken
  | letOp op operands rest ih =>
    have result := Values.transfer_covers evalOp op operands rfl covered
    exact ih (push_covers result covered) taken

theorem transferBlock_of_eval_branch (evalOp : Eval Op) (block : Block Op Label Γ Result) {facts : Facts Γ}
    {env : Env Γ} (covered : Values.Covers facts env) {next : Frame Label}
    (taken : block.eval evalOp (fun term vals => term.eval vals) env = .inl next) :
    ∃ tagged, evalWithSlot evalOp block env = .inl tagged ∧ eraseSlot tagged = next ∧
      ∃ packet, transferBlock evalOp true block facts tagged.label.1 = some packet ∧ packet.Covers next := by
  have projected := (evalWithSlot_projects evalOp block env).trans taken
  cases annotated : evalWithSlot evalOp block env with
  | inr result => simp [annotated] at projected
  | inl tagged =>
    have frame : eraseSlot tagged = next := by simpa [annotated] using projected
    obtain ⟨packet, admitted, covers⟩ := transferBlock_sound evalOp block covered annotated
    exact ⟨tagged, rfl, frame, packet, admitted, frame ▸ covers⟩

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Proofs

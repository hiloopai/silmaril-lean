module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Thms
import Silmaril.SSA.SeaOfNodes.GCM.Dominance.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Proofs

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Block Cfg Edge Terminator)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Values (Facts)
open Values.Successors

variable {Op : OpSignature} {Label : List Width → Type} {Input Result Γ : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op}
variable {blocks : List (Target Label)} {state : State Label Input}

theorem packetAt_mem_packets {source : BlockId Label} (listed : source ∈ NaturalLoop.vertices blocks)
    (slot : EdgeSlot) : packetAt cfg evalOp state source slot ∈ packets cfg evalOp blocks state := by
  apply List.mem_map.mpr
  refine ⟨(source, slot), List.mem_flatMap.mpr ⟨source, listed, ?_⟩, rfl⟩
  exact List.mem_map.mpr ⟨slot, by cases slot <;> decide, rfl⟩

private theorem target_of_admit {edge : Edge Label Γ} {facts : Facts Γ} {allowed : Bool}
    {packet : Packet Label} (sent : admit allowed (packetOf facts edge) = some packet) :
    some ⟨edge.argsTy, edge.label⟩ = some packet.target := by
  cases allowed with
  | false => cases sent
  | true => cases Option.some.inj sent; rfl

private theorem terminator_target {term : Terminator Label Result Γ} {marked : Bool} {facts : Facts Γ}
    {slot : EdgeSlot} {packet : Packet Label} (sent : transferTerminator marked facts term slot = some packet) :
    shape.targetAt term slot = some packet.target := by
  cases term <;> cases slot <;> first | exact target_of_admit sent | cases sent

private theorem block_target (block : Block Op Label Γ Result) {marked : Bool} {facts : Facts Γ}
    {slot : EdgeSlot} {packet : Packet Label} (sent : transferBlock evalOp marked block facts slot = some packet) :
    (shape.ofBlock block).target slot = some packet.target := by
  induction block with
  | terminator term => exact terminator_target sent
  | letOp op operands rest ih => exact ih sent

private theorem packetAt_target {source : BlockId Label} {slot : EdgeSlot} {packet : Packet Label}
    (sent : packetAt cfg evalOp state source slot = some packet) :
    (shape cfg source).target slot = some packet.target := by
  cases source with
  | none => exact block_target cfg.entry sent
  | some target => obtain ⟨_, label⟩ := target; exact block_target (cfg.block label) sent

private theorem appendFacts_mono {args : List Width} {a b : Facts args} {c d : Facts Input}
    (headFacts : a ≤ b) (tailFacts : c ≤ d) : appendFacts a c ≤ appendFacts b d := by
  induction args with
  | nil => exact tailFacts
  | cons w args ih =>
    intro v name
    cases name with
    | here => exact headFacts w .here
    | there name => exact ih (fun v name => headFacts v (.there name)) v name

private theorem packetAt_mono {lhs rhs : State Label Input} (le : lhs ≤ rhs)
    (source : BlockId Label) (slot : EdgeSlot) :
    PacketLE (packetAt cfg evalOp lhs source slot) (packetAt cfg evalOp rhs source slot) := by
  cases source with
  | none => exact transferBlock_mono evalOp cfg.entry (le.1 none) le.2.2.1 slot
  | some target =>
    obtain ⟨args, label⟩ := target
    exact transferBlock_mono evalOp (cfg.block label) (le.1 _) (appendFacts_mono (le.2.2.2 _) le.2.2.1) slot

private theorem packets_grow {lhs rhs : State Label Input} (le : lhs ≤ rhs) :
    ∀ p ∈ packets cfg evalOp blocks lhs, ∃ q ∈ packets cfg evalOp blocks rhs, PacketLE p q := by
  intro p member
  obtain ⟨⟨source, slot⟩, listed, rfl⟩ := List.mem_map.mp member
  exact ⟨_, List.mem_map.mpr ⟨(source, slot), listed, rfl⟩, packetAt_mono le source slot⟩

private theorem isSome_mono {p q : Option (Packet Label)} (le : PacketLE p q) : p.isSome ≤ q.isSome := by
  cases p with
  | none => exact Bool.false_le _
  | some p => obtain ⟨facts, rfl, _⟩ := le; exact le_rfl

variable [DecidableEq (Target Label)]

private theorem goesTo_mono (target : Target Label) {p q : Option (Packet Label)} (le : PacketLE p q) :
    goesTo target p ≤ goesTo target q := by
  cases p with
  | none => exact Bool.false_le _
  | some p => obtain ⟨facts, rfl, _⟩ := le; exact le_rfl

theorem step_mono (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (blocks : List (Target Label))
    (seed : Facts Input) {lhs rhs : State Label Input} (le : lhs ≤ rhs) :
    step cfg evalOp blocks seed lhs ≤ step cfg evalOp blocks seed rhs := by
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · intro source
    cases source with
    | none => exact le_rfl
    | some target =>
      apply Bool.le_iff_imp.mpr
      intro marked
      obtain ⟨listed, found⟩ := Bool.and_eq_true_iff.mp marked
      obtain ⟨p, member, destination⟩ := List.any_eq_true.mp found
      obtain ⟨q, nowMember, grew⟩ := packets_grow le p member
      exact Bool.and_eq_true_iff.mpr ⟨listed, List.any_eq_true.mpr
        ⟨q, nowMember, Bool.le_iff_imp.mp (goesTo_mono target grew) destination⟩⟩
  · intro source slot
    apply Bool.le_iff_imp.mpr
    intro marked
    obtain ⟨listed, present⟩ := Bool.and_eq_true_iff.mp marked
    exact Bool.and_eq_true_iff.mpr ⟨listed, Bool.le_iff_imp.mp (isSome_mono (packetAt_mono le source slot)) present⟩
  · intro target
    by_cases listed : target ∈ blocks
    · simpa [step, listed] using joinIncoming_mono target (packets_grow le (cfg := cfg) (evalOp := evalOp) (blocks := blocks))
    · simp [step, listed]

theorem closed_of_step_le (checked : Dominance.checkClosed cfg blocks = true) {seed : Facts Input}
    (post : step cfg evalOp blocks seed state ≤ state) : Closed cfg evalOp blocks state := by
  refine ⟨Bool.eq_true_of_true_le (post.1 none), ?_, ?_⟩
  · intro source listed slot packet sent
    have actual := Dominance.mem_occurrences_iff.mpr (packetAt_target sent)
    have covered := List.all_eq_true.mp checked source listed
    have represented : packet.target ∈ blocks := of_decide_eq_true (List.all_eq_true.mp covered _ actual)
    have member : some packet ∈ packets cfg evalOp blocks state := sent ▸ packetAt_mem_packets listed slot
    have recorded : state.recorded source slot = true :=
      Bool.le_iff_imp.mp (post.2.1 source slot) (by simp [step, listed, sent])
    have marked : state.marked (some packet.target) = true :=
      Bool.le_iff_imp.mp (post.1 (some packet.target)) (Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true represented, List.any_eq_true.mpr ⟨some packet, member, by simp [goesTo]⟩⟩)
    exact ⟨recorded, represented, marked⟩
  · intro target listed
    simpa [step, listed] using post.2.2.2 target

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Proofs

module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Defs
public import Silmaril.Semantics.Dataflow.Flat.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Proofs

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Frame)
open Silmaril.Semantics.Dataflow (Flat)

variable {Label : List Width → Type} [DecidableEq (Target Label)]

private theorem contribution_mono (target : Target Label) {before after : Option (Packet Label)}
    (related : PacketLE before after) : contribution target before ≤ contribution target after := by
  cases before with
  | none => exact bot_le
  | some packet =>
    obtain ⟨facts, rfl, le⟩ := related
    by_cases same : packet.target = target
    · subst target
      simpa [contribution] using le
    · simp [contribution, same]

private theorem contribution_le_joinIncoming (target : Target Label) {packet : Option (Packet Label)}
    {incoming : List (Option (Packet Label))} (member : packet ∈ incoming) :
    contribution target packet ≤ joinIncoming target incoming := by
  intro v name
  induction incoming with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact Flat.le_join_left _ _
    · exact (ih inTail).trans (Flat.le_join_right _ _)

theorem joinIncoming_mono (target : Target Label) {before after : List (Option (Packet Label))}
    (related : ∀ packet ∈ before, ∃ newer ∈ after, PacketLE packet newer) :
    joinIncoming target before ≤ joinIncoming target after := by
  induction before with
  | nil => exact bot_le
  | cons packet rest ih =>
    obtain ⟨newer, member, grew⟩ := related packet List.mem_cons_self
    have head := (contribution_mono target grew).trans (contribution_le_joinIncoming target member)
    have tail := ih (fun p mem => related p (List.mem_cons_of_mem _ mem))
    exact fun v name => Flat.join_le (head v name) (tail v name)

theorem joinIncoming_covers {incoming : List (Option (Packet Label))} {packet : Packet Label} {next : Frame Label}
    (member : some packet ∈ incoming) (covered : packet.Covers next) :
    Values.Covers (joinIncoming ⟨next.argsTy, next.label⟩ incoming) next.args := by
  obtain ⟨env, rfl, covers⟩ := covered
  intro v name
  apply Flat.covers_mono (contribution_le_joinIncoming packet.target member v name)
  simpa [contribution] using covers name

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Proofs

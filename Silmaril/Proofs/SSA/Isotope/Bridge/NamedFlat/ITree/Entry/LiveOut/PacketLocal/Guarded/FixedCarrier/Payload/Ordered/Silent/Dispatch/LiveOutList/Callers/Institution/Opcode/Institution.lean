module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Observation

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes encodeValue)
open Identity (layout)
open Syntax (Payload Primitives)

attribute [local instance] requestTypes

universe v

theorem reduct_inverse {Φ Ψ : Type} (e : Φ ≃ Ψ) (M : CodedModel.{0,v} Φ Bit) :
    reduct e (reduct e.symm M) = M := by
  cases M with
  | mk store caller handler =>
    have same : (fun (f : Φ) (a : Payload Bit) (s : store) => handler (e.symm (e f)) a s) = handler := by
      funext f a s
      let reply (op : Φ) : Syntax.StateReply (LambdaSSA.Region.packedExitType Recognize.Packets) store :=
        handler op a s
      exact congrArg reply (e.symm_apply_apply f)
    exact congrArg (CodedModel.mk store caller) same

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P Q : FlatInstitution.Signature.{0,0} κ} {slots : List Bool} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {left right : CFG V K P.Instr} {lit : P.Instr → Option Bool}
  (e : P.Instr ≃ Q.Instr) (configs : ConfigurationEnumeration (layout slots))
  (l : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers left lit)
  (r : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers right lit)
  (l' : l.OpcodeRebinding (Q := Q) e) (r' : r.OpcodeRebinding (Q := Q) e)
  (sel sel' : Tag → Bool)

include configs in
theorem entry_rename (M : CodedModel.{0,v} Q.Instr Bit) (s : M.store) :
    let newEntry := l'.val.profile.codedEntry sel
    let oldEntry := l.profile.codedEntry sel
    denote newEntry.region (M.atEntry newEntry) s =
      denote oldEntry.region ((reduct e M).atEntry oldEntry) s := by
  dsimp only
  rw [l'.property]
  exact packed_rename e l.profile configs sel M s

include l l' configs in
theorem named_rename (M : CodedModel.{0,v} Q.Instr Bit) (s : M.store)
    (store : V → Value Runtime) (agrees : store seed = encodeValue ULift.up M.caller.val) :
    observeNamed (left.mapOp e) names registers store (lit ∘ e.symm) M.handler s sel =
      observeNamed left names registers store lit (reduct e M).handler s sel := by
  rw [← l'.val.observe_codedEntry configs sel M store agrees s,
    ← l.observe_codedEntry configs sel (reduct e M) store agrees s]
  exact entry_rename e configs l l' sel M s

include configs in
theorem sat_rename (M : CodedModel.{0,v} Q.Instr Bit) :
    M.Sat (refinementSentence l'.val r'.val sel sel') ↔
      (reduct e M).Sat (refinementSentence l r sel sel') := by
  unfold refinementSentence
  rw [CodedModel.sat_le_iff, CodedModel.sat_le_iff]
  exact forall_congr' fun s => by
    rw [entry_rename e configs l l' sel M s, entry_rename e configs r r' sel' M s]
    rfl

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V)

local notation "cutoff" => callersCutoff l r configs replies sel sel'

theorem countermodel_rename
    (bad : compareCallers? (some l) (some r) configs replies stores stores' sel sel' = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff),
      let M := reduct e.symm (CodedModel.mk (Fin cutoff) c handler)
      ¬ M.Sat (refinementSentence l'.val r'.val sel sel') := by
  obtain ⟨c, handler, _, badSat, _⟩ :=
    compareCallers_countermodel l r configs replies stores stores' sel sel' bad
  let N : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
  refine ⟨c, handler, fun sat => ?_⟩
  have old := (sat_rename e configs l r l' r' sel sel' (reduct e.symm N)).mp sat
  rw [reduct_inverse e N] at old
  exact badSat old

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode

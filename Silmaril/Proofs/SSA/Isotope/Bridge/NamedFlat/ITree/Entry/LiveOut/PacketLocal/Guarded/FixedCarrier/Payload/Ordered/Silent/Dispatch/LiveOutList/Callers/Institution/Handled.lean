module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms
import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.Handled

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes encodeValue)
open Identity (layout)
open Syntax (Payload Primitives)

attribute [local instance] requestTypes

variable {slots : List Bool} {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (inventory : ConfigurationEnumeration (layout slots))
  (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V) (selectLeft selectRight : Tag → Bool)

local notation "verdict" =>
  compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight
local notation "sentence" => refinementSentence lower upper selectLeft selectRight
local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight

theorem countermodel (no : verdict = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      ¬ M.Sat sentence ∧
        ¬ observeHandled source names registers (stores c) literals handler s selectLeft ≤
          observeHandled target names registers (stores' c) literals handler s selectRight := by
  have seeds : ∀ c : Payload Bit, stores c seed = encodeValue ULift.up c.val ∧
      stores' c seed = encodeValue ULift.up c.val := by
    classical
    by_contra bad
    have unknown := (compareCallers_none_iff lower upper inventory replies stores stores'
      selectLeft selectRight).mpr bad
    rw [no] at unknown
    cases unknown
  obtain ⟨c, h, s, refutes, fails⟩ := compareCallers_countermodel lower upper inventory replies
    stores stores' selectLeft selectRight no
  let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, h⟩
  have left := lower.observe_codedEntry inventory selectLeft M (stores c) (seeds c).1 s
  have right := upper.observe_codedEntry inventory selectRight M (stores' c) (seeds c).2 s
  refine ⟨c, h, s, refutes, ?_⟩
  rw [left, right] at fails
  simpa only [observeHandled, Handled.observe_feedback, PacketDispatch.LiveOutList.observeNamed, M] using! fails

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.Handled

module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.State.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.FixedCarrier.State.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier (Runtime)
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes encodeValue)
open Identity (layout)
open Syntax (Payload Primitives)

attribute [local instance] requestTypes

universe v w

theorem codedEntry_renameState {Φ : Type} {slots : List Bool} {literals : Φ → Option Bool} {k : Nat}
    (p : LiveOutList.Profile slots literals k) (inventory : ConfigurationEnumeration (layout slots)) (selected : Tag → Bool)
    (M : CodedModel.{0,v} Φ Bit) {τ : Type w} (e : M.store ≃ τ) (s : M.store) :
    let entry := p.codedEntry selected
    denote entry.region ((M.renameState e).atEntry entry) (e s) =
      (denote entry.region (M.atEntry entry) s).mapState e := by
  dsimp only
  rw [p.observe_codedEntry inventory selected (M.renameState e) (e s), p.observe_codedEntry inventory selected M s]
  exact p.machine.observe_mapState inventory M.caller selected e.toEmbedding M.handler (M.renameState e).handler
    (M.renameState_handler e) ⟨0, M.caller⟩ s

variable {slots : List Bool} {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers target literals)
  (inventory : ConfigurationEnumeration (layout slots)) (selectLeft selectRight : Tag → Bool)

include lower inventory in
theorem named_renameState
    (M : CodedModel.{0,v} P.Instr Bit) {τ : Type w} (e : M.store ≃ τ) (s : M.store)
    (store : V → Value Runtime) (seedValue : store seed = encodeValue ULift.up M.caller.val) :
    LiveOutList.observeNamed source names registers store literals (M.renameState e).handler (e s) selectLeft =
      (LiveOutList.observeNamed source names registers store literals M.handler s selectLeft).mapState e := by
  rw [← lower.observe_codedEntry inventory selectLeft (M.renameState e) store seedValue (e s),
    ← lower.observe_codedEntry inventory selectLeft M store seedValue s]
  exact codedEntry_renameState lower.profile inventory selectLeft M e s

include inventory in
theorem sentence_renameState (M : CodedModel.{0,v} P.Instr Bit) {τ : Type w} (e : M.store ≃ τ) :
    (M.renameState e).Sat (refinementSentence lower upper selectLeft selectRight) ↔
      M.Sat (refinementSentence lower upper selectLeft selectRight) := by
  unfold refinementSentence
  apply M.sat_renameState_iff e
  rintro entry (rfl | rfl) s
  · exact codedEntry_renameState lower.profile inventory selectLeft M e s
  · exact codedEntry_renameState upper.profile inventory selectRight M e s

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V)

local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight
local notation "sentence" => refinementSentence lower upper selectLeft selectRight

theorem permuted_countermodel
    (no : compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight = some false)
    (perm : Equiv.Perm (Fin cutoff)) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      let N := M.renameState perm
      ¬ N.Sat sentence ∧
        ¬ denote (lower.profile.codedEntry selectLeft).region (N.atEntry (lower.profile.codedEntry selectLeft)) (perm s) ≤
          denote (upper.profile.codedEntry selectRight).region (N.atEntry (upper.profile.codedEntry selectRight)) (perm s) := by
  obtain ⟨c, handler, s, fails, separates⟩ :=
    compareCallers_countermodel lower upper inventory replies stores stores' selectLeft selectRight no
  let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
  refine ⟨c, handler, s, fun sat => fails ((sentence_renameState lower upper inventory selectLeft selectRight M perm).mp sat), ?_⟩
  change ¬ denote (lower.profile.codedEntry selectLeft).region
      ((M.renameState perm).atEntry (lower.profile.codedEntry selectLeft)) (perm s) ≤
    denote (upper.profile.codedEntry selectRight).region
      ((M.renameState perm).atEntry (upper.profile.codedEntry selectRight)) (perm s)
  rw [codedEntry_renameState lower.profile inventory selectLeft M perm s,
    codedEntry_renameState upper.profile inventory selectRight M perm s]
  exact (Behaviour.mapState_le_iff perm.toEmbedding _ _).not.mpr separates

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution

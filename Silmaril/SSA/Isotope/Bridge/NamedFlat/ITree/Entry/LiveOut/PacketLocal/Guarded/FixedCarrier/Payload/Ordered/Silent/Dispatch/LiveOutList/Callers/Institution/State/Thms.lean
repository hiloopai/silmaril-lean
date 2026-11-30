module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.State.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.State

/-! # State-isomorphism transport for admitted named refinement sentences -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier (Runtime)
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

universe v w

/-- State renaming commutes with the installed packed entry, including its exit decoration. -/
theorem Profile.codedEntry_renameState {Φ : Type} {slots : List Bool} {literals : Φ → Option Bool} {k : Nat}
    (p : LiveOutList.Profile slots literals k) (inventory : ConfigurationEnumeration (layout slots)) (selected : Tag → Bool)
    (M : CodedModel.{0,v} Φ Bit) {τ : Type w} (e : M.store ≃ τ) (s : M.store) :
    let entry := p.codedEntry selected
    LambdaSSA.UB.Overlay.denote entry.region ((M.renameState e).atEntry entry) (e s) =
      (LambdaSSA.UB.Overlay.denote entry.region (M.atEntry entry) s).mapState e :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.codedEntry_renameState
    p inventory selected M e s

variable {slots : List Bool} {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers target literals)
  (inventory : ConfigurationEnumeration (layout slots)) (selectLeft selectRight : Tag → Bool)

include lower inventory in
/-- The same state renaming commutes with the original named runner at its checked seed. -/
theorem Checked.observeNamed_renameState
    (M : CodedModel.{0,v} P.Instr Bit) {τ : Type w} (e : M.store ≃ τ) (s : M.store)
    (store : V → Value Runtime) (seedValue : store seed = encodeValue ULift.up M.caller.val) :
    LiveOutList.observeNamed source names registers store literals (M.renameState e).handler (e s) selectLeft =
      (LiveOutList.observeNamed source names registers store literals M.handler s selectLeft).mapState e :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.named_renameState
    lower inventory selectLeft M e s store seedValue

include inventory in
/-- Transport both packed endpoints and preserve and reflect satisfaction at the same caller. -/
theorem refinementSentence_renameState_iff (M : CodedModel.{0,v} P.Instr Bit) {τ : Type w} (e : M.store ≃ τ) :
    (M.renameState e).Sat (refinementSentence lower upper selectLeft selectRight) ↔
      M.Sat (refinementSentence lower upper selectLeft selectRight) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.sentence_renameState
    lower upper inventory selectLeft selectRight M e

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V)

local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight
local notation "sentence" => refinementSentence lower upper selectLeft selectRight

/-- A state permutation carries a concrete directed countermodel on the original cutoff. -/
theorem compareCallers_permuted_countermodel
    (no : compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight = some false)
    (perm : Equiv.Perm (Fin cutoff)) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      let N := M.renameState perm
      ¬ N.Sat sentence ∧
        ¬ LambdaSSA.UB.Overlay.denote (lower.profile.codedEntry selectLeft).region (N.atEntry (lower.profile.codedEntry selectLeft)) (perm s) ≤
          LambdaSSA.UB.Overlay.denote (upper.profile.codedEntry selectRight).region (N.atEntry (upper.profile.codedEntry selectRight)) (perm s) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.permuted_countermodel
    lower upper inventory selectLeft selectRight replies stores stores' no perm

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

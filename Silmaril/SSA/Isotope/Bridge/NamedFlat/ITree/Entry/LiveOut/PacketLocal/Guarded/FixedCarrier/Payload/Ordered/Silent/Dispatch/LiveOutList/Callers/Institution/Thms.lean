module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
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

universe v

/-- The installed packed entry has the exact stateful dispatcher observation
from its typed incoming caller. -/
theorem Profile.observe_codedEntry {Φ : Type} {slots : List Bool} {literals : Φ → Option Bool} {k : Nat}
    (p : Profile slots literals k) (inventory : ConfigurationEnumeration (layout slots)) (selected : Tag → Bool)
    (M : CodedModel.{0,v} Φ Bit) (s : M.store) :
    LambdaSSA.UB.Overlay.denote (p.codedEntry selected).region (M.atEntry (p.codedEntry selected)) s =
      p.machine.observeAt inventory M.caller ⟨0, M.caller⟩ M.handler s selected :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.packed_observes
    p inventory selected M s

variable {slots : List Bool} {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (inventory : ConfigurationEnumeration (layout slots))
  (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V) (selectLeft selectRight : Tag → Bool)

omit [DecidableEq P.Instr] in
include inventory selectLeft in
/-- The installed packed entry has exactly the original named observation at the agreeing seed. -/
theorem Checked.observe_codedEntry
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
    (M : CodedModel.{0,v} P.Instr Bit) (store : V → Value Runtime)
    (seedValue : store seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    LambdaSSA.UB.Overlay.denote (ck.profile.codedEntry selectLeft).region (M.atEntry (ck.profile.codedEntry selectLeft)) s =
      LiveOutList.observeNamed source names registers store literals M.handler s selectLeft :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.named_observes
    inventory selectLeft ck M store seedValue s

local notation "verdict" =>
  compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight

local notation "sentence" => refinementSentence lower upper selectLeft selectRight

local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight

omit [DecidableEq P.Instr] in
include inventory in
/-- The existing coded sentence compares the original named runners at every initial state of this model. -/
theorem refinementSentence_sat_iff (M : CodedModel.{0,v} P.Instr Bit)
    (seedValue : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (seedValue' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      LiveOutList.observeNamed source names registers (stores M.caller) literals M.handler s selectLeft ≤
        LiveOutList.observeNamed target names registers (stores' M.caller) literals M.handler s selectRight :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.sat_iff_named
    lower upper inventory stores stores' selectLeft selectRight M seedValue seedValue'

/-- Acceptance establishes satisfaction for every deterministic coded model, hence at both caller Bits. -/
theorem compareCallers_satisfies (yes : verdict = some true) (M : CodedModel.{0,v} P.Instr Bit) :
    M.Sat sentence :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.accepts
    lower upper inventory replies stores stores' selectLeft selectRight yes M

/-- Rejection supplies a coded model and an initial state on the original cutoff that refute the same sentence. -/
theorem compareCallers_countermodel (no : verdict = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      ¬ M.Sat sentence ∧
        ¬ LambdaSSA.UB.Overlay.denote (lower.profile.codedEntry selectLeft).region (M.atEntry (lower.profile.codedEntry selectLeft)) s ≤
          LambdaSSA.UB.Overlay.denote (upper.profile.codedEntry selectRight).region (M.atEntry (upper.profile.codedEntry selectRight)) s :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.rejects
    lower upper inventory replies stores stores' selectLeft selectRight no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

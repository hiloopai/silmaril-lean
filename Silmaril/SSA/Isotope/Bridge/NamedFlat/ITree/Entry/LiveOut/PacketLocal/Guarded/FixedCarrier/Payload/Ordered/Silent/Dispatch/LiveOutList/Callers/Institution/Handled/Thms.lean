module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms
import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled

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

/-- Direct handling agrees with the named feedback observer, independently
of admission. -/
theorem observeHandled_eq_observeNamed {V K : Type 1} [DecidableEq V] [DecidableEq K]
    {Φ : Type} {σ : Type v} {d : Nat}
    (source : CFG V K Φ) (keys : Fin (d + 2) ≃ K) (registers : List V) (store : V → Value Runtime)
    (literals : Φ → Option Bool) (prim : Syntax.StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :
    observeHandled source keys registers store literals prim s selected =
      observeNamed source keys registers store literals prim s selected :=
  Handled.observe_feedback _ _ _ _ _ _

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
/-- The original tree and the installed packed entry agree at each
typed caller and initial handler state with an agreeing seed. -/
theorem Checked.observeHandled_codedEntry
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
    (inventory : ConfigurationEnumeration (layout slots)) (selected : Tag → Bool)
    (M : CodedModel.{0,v} P.Instr Bit) (store : V → Value Runtime)
    (seedValue : store seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    observeHandled source names registers store literals M.handler s selected =
      LambdaSSA.UB.Overlay.denote (ck.profile.codedEntry selected).region (M.atEntry (ck.profile.codedEntry selected)) s :=
  (observeHandled_eq_observeNamed _ _ _ _ _ _ _ _).trans
    (ck.observe_codedEntry inventory selected M store seedValue s).symm

local notation "verdict" =>
  compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight

local notation "sentence" => refinementSentence lower upper selectLeft selectRight

local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight

omit [DecidableEq P.Instr] in
include inventory in
/-- Satisfaction of the same packed sentence is equivalent to ordering
the handled original trees at every initial state of the model. -/
theorem refinementSentence_sat_iff_handled (M : CodedModel.{0,v} P.Instr Bit)
    (seedValue : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (seedValue' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      observeHandled source names registers (stores M.caller) literals M.handler s selectLeft ≤
        observeHandled target names registers (stores' M.caller) literals M.handler s selectRight := by
  simpa only [observeHandled_eq_observeNamed] using
    refinementSentence_sat_iff lower upper inventory stores stores' selectLeft selectRight M seedValue seedValue'

/-- A known positive whole-input verdict orders the handled trees at
either typed caller, for any deterministic typed handler and state. -/
theorem compareCallers_handled_sound (yes : verdict = some true)
    (M : CodedModel.{0,v} P.Instr Bit) (s : M.store) :
    observeHandled source names registers (stores M.caller) literals M.handler s selectLeft ≤
      observeHandled target names registers (stores' M.caller) literals M.handler s selectRight := by
  simpa only [observeHandled_eq_observeNamed] using
    compareCallers_acceptance_sound lower upper inventory replies stores stores' selectLeft selectRight yes M.caller M.handler s

/-- Rejection gives a model and a shared initial state on the existing
cutoff that refute the sentence and distinguish the actual handled trees. -/
theorem compareCallers_handled_countermodel (no : verdict = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      ¬ M.Sat sentence ∧
        ¬ observeHandled source names registers (stores c) literals handler s selectLeft ≤
          observeHandled target names registers (stores' c) literals handler s selectRight :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution.Handled.countermodel
    lower upper inventory replies stores stores' selectLeft selectRight no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

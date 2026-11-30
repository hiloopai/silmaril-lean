module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Versioned.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Thms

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
open Syntax (Payload Primitives StatePrimitives)

attribute [local instance] requestTypes

universe v

variable {slots : List Bool} {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

/-- The two actual runners agree under the same typed handler, at the
mutable store given by the initial version-zero bindings. Both observe
selected UB at the same original ordered exit. -/
theorem Checked.observeVersioned_eq_handled
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
    {σ : Type v} (input : V × Nat → Value Runtime) (prim : StatePrimitives P.Instr σ)
    (s : σ) (selected : Tag → Bool) :
    ck.observeVersioned input prim s selected =
      observeHandled source names registers (fun r => input (r, 0)) literals prim s selected := by
  rw [observeVersioned, ck.admitted.observe_versionedRaw]
  simp [observeHandled, fields, List.map_map, Function.comp_def]

/-- The versioned runner agrees pointwise with the installed coded endpoint
at the caller whose Bit is bound by the original seed at version zero. -/
theorem Checked.observeVersioned_codedEntry
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
    (inventory : ConfigurationEnumeration (layout slots)) (selected : Tag → Bool)
    (M : CodedModel.{0,v} P.Instr Bit) (input : V × Nat → Value Runtime)
    (seedValue : input (seed, 0) = encodeValue ULift.up M.caller.val) (s : M.store) :
    ck.observeVersioned input M.handler s selected =
      LambdaSSA.UB.Overlay.denote (ck.profile.codedEntry selected).region (M.atEntry (ck.profile.codedEntry selected)) s :=
  (ck.observeVersioned_eq_handled input M.handler s selected).trans
    (ck.observeHandled_codedEntry inventory selected M _ seedValue s)

variable (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (inventory : ConfigurationEnumeration (layout slots))
  (input input' : Payload Bit → V × Nat → Value Runtime)
  (selectLeft selectRight : Tag → Bool)

local notation "stores" => (fun c r => input c (r, 0))
local notation "stores'" => (fun c r => input' c (r, 0))
local notation "sentence" => refinementSentence lower upper selectLeft selectRight

include inventory in
/-- The existing sentence compares the two actual versioned observations
at every initial handler state for the agreeing caller. -/
theorem refinementSentence_sat_iff_versioned (M : CodedModel.{0,v} P.Instr Bit)
    (seedValue : input M.caller (seed, 0) = encodeValue ULift.up M.caller.val)
    (seedValue' : input' M.caller (seed, 0) = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      lower.observeVersioned (input M.caller) M.handler s selectLeft ≤
        upper.observeVersioned (input' M.caller) M.handler s selectRight := by
  simpa only [Checked.observeVersioned_eq_handled] using
    refinementSentence_sat_iff_handled lower upper inventory stores stores' selectLeft selectRight M seedValue seedValue'

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "verdict" =>
  compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight
local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight

/-- Acceptance transports to the versioned pair for both caller Bits
and every shared typed deterministic handler and initial state. -/
theorem compareCallers_versioned_sound (yes : verdict = some true)
    (M : CodedModel.{0,v} P.Instr Bit) (s : M.store) :
    lower.observeVersioned (input M.caller) M.handler s selectLeft ≤
      upper.observeVersioned (input' M.caller) M.handler s selectRight := by
  simpa only [Checked.observeVersioned_eq_handled] using
    compareCallers_handled_sound lower upper inventory replies stores stores' selectLeft selectRight yes M s

/-- Reuse the same cutoff model, caller and initial state to falsify the
sentence and separate the actual versioned pair. -/
theorem compareCallers_versioned_countermodel (no : verdict = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      ¬ M.Sat sentence ∧
        ¬ lower.observeVersioned (input c) handler s selectLeft ≤
          upper.observeVersioned (input' c) handler s selectRight := by
  simpa only [Checked.observeVersioned_eq_handled] using
    compareCallers_handled_countermodel lower upper inventory replies stores stores' selectLeft selectRight no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

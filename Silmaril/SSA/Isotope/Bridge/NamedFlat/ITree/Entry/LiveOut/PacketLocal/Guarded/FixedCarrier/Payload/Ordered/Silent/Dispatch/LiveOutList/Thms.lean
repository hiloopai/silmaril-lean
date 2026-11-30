module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit numberedInterface requestTypes encodeValue)
open Identity (layout)
open LiveBit (rawWithLiterals)
open Syntax (Payload StatePrimitives Primitives)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

/-- The accepted readback computes the original mutable runner's observation,
including the complete record, handler state and exit decoration. -/
theorem Checked.observe_normalized
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
    (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit) (store : V → Value Runtime)
    (seedValue : store seed = encodeValue ULift.up caller.val)
    {σ : Type v} (prim : StatePrimitives P.Instr σ) (s : σ) (selected : Tag → Bool) :
    observeNamed source names registers store literals prim s selected =
      ck.profile.machine.observeAt configs caller ⟨0, caller⟩ prim s selected :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.observes ck configs caller store seedValue prim s selected

/-- The legacy public observer is the two-slot specialization. -/
theorem observeNamed_two {Φ : Type} {σ : Type v} {d : Nat}
    (source : CFG V K Φ) (keys : Fin (d + 2) ≃ K) (first second : V) (store : V → Value Runtime)
    (literals : Φ → Option Bool) (prim : StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :
    observeNamed source keys [first, second] store literals prim s selected =
      Identity.observeNamedNumbered source keys first second store literals prim s selected := rfl

variable [DecidableEq P.Instr]
  (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (caller : Payload Bit) (store store' : V → Value Runtime) (selected selected' : Tag → Bool)

local notation "verdict" => compare? (some lower) (some upper) configs replies caller store store' selected selected'
local notation "cutoff" => lower.profile.machine.productCutoff configs caller upper.profile.machine replies selected selected'

/-- Acceptance proves refinement of the original named runners under the same deterministic interpreter and initial state. -/
theorem compare_acceptance_sound {σ : Type v} (yes : verdict = some true) (prim : StatePrimitives P.Instr σ) (s : σ) :
    observeNamed source names registers store literals prim s selected ≤
      observeNamed target names registers store' literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.accepts lower upper configs replies caller store store' selected selected' yes prim s

/-- Rejection gives an interpreter and initial state on the existing reachable-pair cutoff that separate the original runners. -/
theorem compare_rejection_witness (no : verdict = some false) :
    ∃ (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
      ¬ observeNamed source names registers store literals prim s selected ≤
        observeNamed target names registers store' literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.rejects lower upper configs replies caller store store' selected selected' no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

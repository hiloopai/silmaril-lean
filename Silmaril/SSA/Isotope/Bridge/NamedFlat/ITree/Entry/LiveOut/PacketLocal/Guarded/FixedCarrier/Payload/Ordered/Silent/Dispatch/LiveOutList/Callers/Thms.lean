module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers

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

/-- Checking the two constructor values covers every typed Bit caller. -/
theorem seedsMatch_iff {V : Type 1} (seed : V) (stores : CallerStores V) :
    seedsMatch seed stores = true ↔ ∀ caller, stores caller seed = encodeValue ULift.up caller.val :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.seeds_match_iff seed stores

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

local notation "verdict" =>
  compareCallers? (some lower) (some upper) configs replies stores stores' selected selected'
local notation "cutoff" => callersCutoff lower upper configs replies selected selected'
/-- With admitted endpoints, unknown means an invalid seed binding for some caller. -/
theorem compareCallers_none_iff :
    verdict = none ↔ ¬ (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.none_iff
    lower upper configs replies stores stores' selected selected'

/-- Acceptance compares the original named runs at every typed caller and shared initial state. -/
theorem compareCallers_acceptance_sound {σ : Type v} (yes : verdict = some true)
    (caller : Payload Bit) (prim : StatePrimitives P.Instr σ) (s : σ) :
    observeNamed source names registers (stores caller) literals prim s selected ≤
      observeNamed target names registers (stores' caller) literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.accepts
    lower upper configs replies stores stores' selected selected' yes caller prim s

/-- Rejection identifies a failing caller and a shared handler and initial state on the whole-input cutoff. -/
theorem compareCallers_rejection_witness (no : verdict = some false) :
    ∃ (caller : Payload Bit) (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
      compare? (some lower) (some upper) configs replies caller (stores caller) (stores' caller) selected selected' = some false ∧
      ¬ observeNamed source names registers (stores caller) literals prim s selected ≤
        observeNamed target names registers (stores' caller) literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.rejects
    lower upper configs replies stores stores' selected selected' no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

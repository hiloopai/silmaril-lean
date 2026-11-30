module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Product.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Product

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration blockPoint)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)
open Syntax (Payload StatePrimitives Primitives)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)

attribute [local instance] requestTypes

universe v w
/-- The normalized feedback reproduces the complete structural observation. -/
theorem Machine.observe_feedback {Φ : Type} {slots : List Bool} {A : Syntax.Ty}
    (p : Machine Φ slots A) (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit)
    {σ : Type v} (prim : StatePrimitives Φ σ) (selected : Tag → Bool) (q : Packet (layout slots)) (s : σ) :
    p.observeAt configs caller q prim s selected =
      (Feedback.close (p.feedback configs caller prim selected) (blockPoint q s)).bind
        (fun i a t => if selected i then ⊤ else WithTop.some {Outcome.ret i a t}) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.observe_feedback
    p configs caller prim selected q s

/-- A compatible state embedding commutes with the full decorated observation. -/
theorem Machine.observe_mapState {Φ : Type} {slots : List Bool} {A : Syntax.Ty}
    (p : Machine Φ slots A) (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit)
    {σ : Type v} {τ : Type w}
    (selected : Tag → Bool) (e : σ ↪ τ) (prim : StatePrimitives Φ σ) (other : StatePrimitives Φ τ)
    (agree : ∀ f a s, other f a (e s) = (prim f a s).mapState e)
    (q : Packet (layout slots)) (s : σ) :
    p.observeAt configs caller q other (e s) selected =
      (p.observeAt configs caller q prim s selected).mapState e :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.observe_mapState
    p configs caller selected e prim other agree q s

section Product

variable {Φ : Type} {slots : List Bool} {A : Syntax.Ty} [DecidableEq Φ]
  (p : Machine Φ slots A) (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit)
  (other : Machine Φ slots A) (replies : ReplyEnumeration (Recognize.signature Φ))
  (selected selected' : Tag → Bool)

theorem Machine.acceptance_sound {σ : Type v}
    (yes : p.checkProduct configs caller other replies selected selected' = true)
    (prim : StatePrimitives Φ σ) (s : σ) :
    p.observeAt configs caller ⟨0, caller⟩ prim s selected ≤
      other.observeAt configs caller ⟨0, caller⟩ prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.machine_accepts p configs caller other replies selected selected' yes prim s

/-- The same reachable-pair witness can be replayed within a larger cutoff. -/
theorem Machine.rejection_witness_of_le {cutoff : Nat}
    (bound : p.productCutoff configs caller other replies selected selected' ≤ cutoff)
    (no : p.checkProduct configs caller other replies selected selected' = false) :
    ∃ (prim : Primitives Φ cutoff) (s : Fin cutoff),
      ¬ p.observeAt configs caller ⟨0, caller⟩ prim s selected ≤
        other.observeAt configs caller ⟨0, caller⟩ prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.machine_rejects_of_le
    p configs caller other replies selected selected' bound no

theorem Machine.rejection_witness (no : p.checkProduct configs caller other replies selected selected' = false) :
    let cutoff := p.productCutoff configs caller other replies selected selected'
    ∃ (prim : Primitives Φ cutoff) (s : Fin cutoff),
      ¬ p.observeAt configs caller ⟨0, caller⟩ prim s selected ≤
        other.observeAt configs caller ⟨0, caller⟩ prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.machine_rejects p configs caller other replies selected selected' no

end Product

variable {slots : List Bool} (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit)

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {seed first second : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : Checked (P := P) (seed := seed) (first := first) (second := second) (names := names) source literals)
  (upper : Checked (P := P) (seed := seed) (first := first) (second := second) (names := names) target literals)
  (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (store store' : V → Value Runtime) (selected selected' : Tag → Bool)

local notation "verdict" => PacketDispatch.compare? (some lower) (some upper) configs replies caller store store' selected selected'
local notation "cutoff" => lower.profile.productCutoff configs caller upper.profile replies selected selected'

/-- With two exact admissions, unknown means a failed caller binding. -/
theorem compare_none_iff :
    verdict = none ↔ Silent.matchesCaller caller (store seed) = false ∨
      Silent.matchesCaller caller (store' seed) = false :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.none_iff configs caller lower upper replies store store' selected selected'

/-- A positive verdict proves refinement for the same arbitrary deterministic handler and initial state. -/
theorem compare_acceptance_sound {σ : Type v} (yes : verdict = some true)
    (prim : StatePrimitives P.Instr σ) (s : σ) :
    Identity.observeNamedNumbered source names first second store literals prim s selected ≤
      Identity.observeNamedNumbered target names first second store' literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.accepts configs caller lower upper replies store store' selected selected' yes prim s

/-- A negative verdict constructs a shared typed handler and initial state on the visited-pair cutoff. -/
theorem compare_rejection_witness (bad : verdict = some false) :
    ∃ (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
      ¬ Identity.observeNamedNumbered source names first second store literals prim s selected ≤
        Identity.observeNamedNumbered target names first second store' literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.rejects configs caller lower upper replies store store' selected selected' bad

/-- The finite cutoff suffices for comparing the original named observations at the agreed caller. -/
theorem compare_cutoff_iff (seedValue : store seed = Recognize.encodeValue ULift.up caller.val)
    (seedValue' : store' seed = Recognize.encodeValue ULift.up caller.val) :
    verdict = some true ↔
      ∀ (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
        Identity.observeNamedNumbered source names first second store literals prim s selected ≤
          Identity.observeNamedNumbered target names first second store' literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.cutoff_iff configs caller lower upper replies store store' selected selected' seedValue seedValue'

/-- At the agreed caller, acceptance is equivalent to refinement over all deterministic stores of type `Type`. -/
theorem compare_acceptance_iff (seedValue : store seed = Recognize.encodeValue ULift.up caller.val)
    (seedValue' : store' seed = Recognize.encodeValue ULift.up caller.val) :
    verdict = some true ↔
      ∀ (σ : Type) (prim : StatePrimitives P.Instr σ) (s : σ),
        Identity.observeNamedNumbered source names first second store literals prim s selected ≤
          Identity.observeNamedNumbered target names first second store' literals prim s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.accepts_iff configs caller lower upper replies store store' selected selected' seedValue seedValue'

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

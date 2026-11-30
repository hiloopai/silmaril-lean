module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Defs

/-! # Reachable product for named Bit dispatch with ordered live-outs -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (Head ConfigurationEnumeration ReplyEnumeration blockPoint)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
  (headProductMismatch? headProductCutoff)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits)
open Recognize (Bit requestTypes)
open Identity (layout)
open Syntax (Payload StatePrimitives)

attribute [local instance] requestTypes

universe v

variable {Φ : Type} {slots : List Bool} {A : Syntax.Ty}
  (p : Machine Φ slots A) (configs : ConfigurationEnumeration (layout slots))
  (caller : Payload Bit)

/-- Mark exits after silent exposure. A selected return uses the original ordered tag. -/
def Machine.head (selected : Tag → Bool) (q : Packet (layout slots)) :
    Head (Recognize.signature Φ) (layout slots) :=
  match p.scan caller configs.configs.length q with
  | none => .diverge
  | some (_, .exit i _) => .exit i (selected i)
  | some (_, .diverge) => .diverge
  | some (_, .request f a next) => .request f a next

/-- Read the ordered result from the configuration that actually returned. -/
def Machine.result (q : Packet (layout slots)) (i : Tag) : Packet (Exits A) :=
  match p.scan caller configs.configs.length q with
  | some (origin, _) => p.returnPacket caller origin i
  | none => p.fallback i

noncomputable def Machine.feedback {σ : Type v}
    (prim : StatePrimitives Φ σ) (selected : Tag → Bool) : Feedback.Run (layout slots) (Exits A) Unit σ := by
  classical
  exact fun point => match point with
    | .entry s => WithTop.some {Outcome.ret (Feedback.internal (layout slots) (Exits A) 0) caller.val s}
    | .block i a s =>
      if h : Shape.ValueTyped Syntax.atomType a ((layout slots).get i) then
        let q : Packet (layout slots) := ⟨i, ⟨a, h⟩⟩
        match (p.head configs caller selected q).execute prim s with
        | .exit j _ t => WithTop.some {Feedback.external (layout slots) (Exits A) (.ret j (p.result configs caller q j).2.val t)}
        | .repeat next t => WithTop.some {Outcome.ret (Feedback.internal (layout slots) (Exits A) next.1) next.2.val t}
        | .fault t => WithTop.some {Outcome.fault t}
        | .diverge => WithTop.some {Outcome.diverge}
      else WithTop.some {Outcome.diverge}

/-- The product keeps the same full typed configurations and shared replies.
The local exit comparison includes the full structural return tuple. -/
def Machine.checkProduct [DecidableEq Φ] (other : Machine Φ slots A) (replies : ReplyEnumeration (Recognize.signature Φ))
    (selected selected' : Tag → Bool) : Bool :=
  (headProductMismatch? (p.head configs caller selected) (other.head configs caller selected')
    (fun q i => (p.result configs caller q i).2.val) (fun q i => (other.result configs caller q i).2.val)
    (⟨0, caller⟩, ⟨0, caller⟩) replies configs configs).isNone

def Machine.productCutoff [DecidableEq Φ] (other : Machine Φ slots A) (replies : ReplyEnumeration (Recognize.signature Φ))
    (selected selected' : Tag → Bool) : Nat :=
  headProductCutoff (p.head configs caller selected) (other.head configs caller selected')
    (⟨0, caller⟩, ⟨0, caller⟩) replies configs configs

variable {Φ : Type} {slots : List Bool} (p : Profile Φ slots)

abbrev Profile.head := p.machine.head

abbrev Profile.result := p.machine.result

noncomputable abbrev Profile.feedback {σ : Type v} := p.machine.feedback (σ := σ)

abbrev Profile.checkProduct [DecidableEq Φ] (configs : ConfigurationEnumeration (layout slots))
    (caller : Payload Bit) (other : Profile Φ slots) :=
  p.machine.checkProduct configs caller other.machine

abbrev Profile.productCutoff [DecidableEq Φ] (configs : ConfigurationEnumeration (layout slots))
    (caller : Payload Bit) (other : Profile Φ slots) :=
  p.machine.productCutoff configs caller other.machine

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} {seed first second : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {source target : CFG V K P.Instr}
  {literals : P.Instr → Option Bool}

/-- A refused exact admission or caller binding yields unknown. -/
def compare? [DecidableEq P.Instr]
    (left : Option (Checked (P := P) (seed := seed) (first := first) (second := second)
      (names := names) source literals))
    (right : Option (Checked (P := P) (seed := seed) (first := first) (second := second)
      (names := names) target literals))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (caller : Payload Bit) (store store' : V → Value Runtime) (selected selected' : Tag → Bool) : Option Bool :=
  match left, right with
  | some lower, some upper =>
    if Silent.matchesCaller caller (store seed) && Silent.matchesCaller caller (store' seed) then
      some (lower.profile.checkProduct configs caller upper.profile replies selected selected')
    else none
  | _, _ => none

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

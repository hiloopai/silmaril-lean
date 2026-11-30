module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Payload.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Defs

/-! # Packed refinement sentences for admitted ordered named live-outs -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent.Native (withExitUB)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedEntry)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)
open Silmaril.Logic.Institution.Observational (Sentence)

attribute [local instance] requestTypes

/-- Install the ordered record at its returning row. The caller decoding
is identity at the original Bit interface. -/
def Profile.codedEntry {Φ : Type} {slots : List Bool} {literals : Φ → Option Bool} {k : Nat}
    (p : Profile slots literals k) (selected : Tag → Bool) :
    CodedEntry Φ Bit (Exits (resultType k)) :=
  ⟨Bit, id, withExitUB ((p.machine.control (fun _ => false)).nativeWithOutput p.output) selected⟩

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} {slots : List Bool} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

/-- The existing packed dispatcher sentence over the full ordered result type. -/
def refinementSentence
    (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
    (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
    (selected selected' : Tag → Bool) :
    Sentence (CodedEntry P.Instr Bit (Exits (resultType registers.length))) :=
  .le (lower.profile.codedEntry selected) (upper.profile.codedEntry selected')

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

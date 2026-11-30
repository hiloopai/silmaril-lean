module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Thms

/-! # Compare an admitted named dispatcher at both caller Bits -/

@[expose] public section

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

/-- The two inhabitants of the caller type, in left-to-right sum order. -/
def callerBit : Bool → Payload Bit
  | false => ⟨.inl .unit, .inl .unit⟩
  | true => ⟨.inr .unit, .inr .unit⟩

/-- Each caller supplies a store at the original named entry. -/
abbrev CallerStores (V : Type 1) := Payload Bit → V → Value Runtime

def seedsMatch {V : Type 1} (seed : V) (stores : CallerStores V) : Bool :=
  Silent.matchesCaller (callerBit false) (stores (callerBit false) seed) &&
    Silent.matchesCaller (callerBit true) (stores (callerBit true) seed)

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

section Checked

variable (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (selected selected' : Tag → Bool)

/-- The largest of the two existing reachable-pair cutoffs suffices. -/
def callersCutoff : Nat :=
  max (lower.profile.machine.productCutoff configs (callerBit false) upper.profile.machine replies selected selected')
    (lower.profile.machine.productCutoff configs (callerBit true) upper.profile.machine replies selected selected')

end Checked

/-- Check both typed callers after the exact admissions and all four seed
bindings have been checked. A failed admission or binding gives unknown. -/
def compareCallers?
    (left : Option (Checked (P := P) (seed := seed) (names := names) registers source literals))
    (right : Option (Checked (P := P) (seed := seed) (names := names) registers target literals))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (stores stores' : CallerStores V) (selected selected' : Tag → Bool) : Option Bool :=
  match left, right with
  | some lower, some upper =>
    if seedsMatch seed stores && seedsMatch seed stores' then
      some (lower.profile.machine.checkProduct configs (callerBit false) upper.profile.machine replies selected selected' &&
        lower.profile.machine.checkProduct configs (callerBit true) upper.profile.machine replies selected selected')
    else none
  | _, _ => none

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

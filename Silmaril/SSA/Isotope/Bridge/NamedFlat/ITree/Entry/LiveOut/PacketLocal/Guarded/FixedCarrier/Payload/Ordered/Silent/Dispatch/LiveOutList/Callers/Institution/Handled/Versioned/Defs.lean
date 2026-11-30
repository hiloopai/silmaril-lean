module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Defs

/-! # Decorated observations of the actual versioned named table -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA (FiniteCFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (numberedInterface requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

universe v

/-- Run the admitted lexical SSA table under the shared primitive trees.
The versioner packs the live-outs into the exit argument. Use the
original ordered labels, then handle requests and decorate selected exits. -/
noncomputable def Checked.observeVersioned {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
    {P : FlatInstitution.Signature.{0, 0} κ} {slots : List Bool} {seed : V}
    {names : Fin ((layout slots).length + 2) ≃ K}
    {registers : List V} {source : CFG V K P.Instr} {literals : P.Instr → Option Bool}
    (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
    {σ : Type v} (input : V × Nat → Value Runtime) (prim : Syntax.StatePrimitives P.Instr σ)
    (s : σ) (selected : Tag → Bool) :=
  let A := resultType registers.length
  let tree := CFG.Cyclic.runSSA (treeModel (LiveBit.rawWithLiterals literals))
    ck.admitted.versioned.source input >>= fun out =>
      pure (FiniteCFG.packedTreeOutput (treeExitNumber (numberedInterface (κ := κ) seed names).exits out))
  Handled.observe prim (constructorDecoder A) tree s selected A

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled.Defs

/-! # Handling the original named trees of ordered Bit sentences -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)

attribute [local instance] Recognize.requestTypes

universe v

/-- Handle requests of the original named execution tree, using its
mutable exit store for the selected fields in the supplied order. -/
noncomputable def observeHandled {V K : Type 1} [DecidableEq V] [DecidableEq K]
    {Φ : Type} {σ : Type v} {d : Nat}
    (source : CFG V K Φ) (keys : Fin (d + 2) ≃ K) (registers : List V) (store : V → Value Runtime)
    (literals : Φ → Option Bool) (prim : Syntax.StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :=
  let A := resultType registers.length
  Handled.observe prim (constructorDecoder A)
    (LiveOut.observeRaw (LiveBit.rawWithLiterals literals)
      [keys ((0 : Tag).natAdd d), keys ((1 : Tag).natAdd d)] (fun _ => registers) source store)
    s selected A

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

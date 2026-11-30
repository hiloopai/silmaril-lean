module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled

open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Exits)

attribute [local instance] Recognize.requestTypes

universe v

/-- The residual-tree run agrees with singleton feedback on every tree.
The equality includes both forms of ordinary divergence and the
postprocessing of selected exits. -/
theorem observe_feedback {Φ : Type} {σ : Type v} (prim : Syntax.StatePrimitives Φ σ)
    (decode : ExitDecoder) (tree : RunTree Φ) (s : σ) (selected : Fin Exits.length → Bool)
    (exitType : Syntax.Ty) :
    observe prim decode tree s selected exitType =
      decorateOn prim selected (observeOn prim tree s decode) exitType :=
  Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled.observe_feedback
    prim decode tree s selected exitType

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled

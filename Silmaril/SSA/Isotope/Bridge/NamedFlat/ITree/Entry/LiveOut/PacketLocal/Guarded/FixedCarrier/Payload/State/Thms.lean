module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier

open LambdaSSA.UB.Overlay
open Silmaril.Elgot.ITree (ret vis diverge)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Endpoint Exits)

open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (Head blockPoint)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)

attribute [local instance] Recognize.requestTypes

universe v

/-- Typed head replay implements deterministic feedback with structural return packets. -/
theorem observe_head_feedback {Φ : Type} {R : List Syntax.Ty} {A : Syntax.Ty} {σ : Type v}
    (head : Packet R → Head (Recognize.signature Φ) R)
    (returns : Packet R → Tag → Packet (Exits A))
    (tag_eq : ∀ p i, (returns p i).1 = i) (selected : Tag → Bool)
    (prim : Syntax.StatePrimitives Φ σ) (feedback : Feedback.Run R (Exits A) Unit σ)
    (feedbackRows : ∀ p s, feedback (blockPoint p s) =
      match (head p).execute prim s with
      | .exit i _ t => WithTop.some {Feedback.external R (Exits A) (.ret i (returns p i).2.val t)}
      | .repeat q t => WithTop.some {Outcome.ret (Feedback.internal R (Exits A) q.1) q.2.val t}
      | .fault t => WithTop.some {Outcome.fault t}
      | .diverge => WithTop.some {Outcome.diverge})
    (tree : Packet R → RunTree Φ) (roots : ∀ p, tree p =
      match head p with
      | .exit i _ => ret (packedReturn (returns p i))
      | .diverge => diverge
      | .request f arg next => vis (.call f arg) (fun r => tree (next r.1 r.2)))
    (decode : ExitDecoder) (decodes : ∀ p : Packet (Exits A), decode (packedReturn p) = some (p.1, p.2.val))
    (p : Packet R) (s : σ) :
    decorateOn prim selected (observeOn prim (tree p) s decode) A =
      (Feedback.close feedback (blockPoint p s)).bind
        (fun i value t => if selected i then ⊤ else WithTop.some {Outcome.ret i value t}) :=
  Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.State.observe_head_feedback
    head returns tag_eq selected prim feedback feedbackRows tree roots decode decodes p s

/-- Exact root replay preserves the payload-sensitive observation for any
store type, including primitive faults and genuine infinite transfers. -/
theorem observe_roots_on {Φ : Type} {R : List Syntax.Ty} {A : Syntax.Ty} {σ : Type v}
    (g : Endpoint (Recognize.signature Φ) R A)
    (caller : Syntax.Payload (R.get g.control.entry)) (prim : Syntax.StatePrimitives Φ σ)
    (tree : Packet R → RunTree Φ) (roots : RootAgrees g caller tree) (decode : ExitDecoder)
    (decodes : ∀ p : Packet (Exits A), decode (packedReturn p) = some (p.1, p.2.val))
    (p : Packet R) (s : σ) :
    decorateOn prim g.control.selected (observeOn prim (tree p) s decode) A =
      g.observeAt caller prim p s :=
  Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.State.observe_roots_on
    g caller prim tree roots decode decodes p s

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier

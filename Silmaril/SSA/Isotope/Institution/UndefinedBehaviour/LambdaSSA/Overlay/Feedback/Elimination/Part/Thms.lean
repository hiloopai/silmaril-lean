module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Transport.Defs
public import Silmaril.Semantics.Elgot.Thms
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Part

/-! # Deterministic feedback as partial iteration -/

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Feedback.Graph

open Silmaril.Elgot (iter)

universe u

/-- A total deterministic transition graph has one terminal result or
an infinite path. Partial iteration records the former by membership
and the latter by an undefined result. -/
theorem close_iter {P O : Type u} (next : P → P ⊕ O) (diverge : O) (p : P) :
    (transitions next diverge).close p =
      WithTop.some {o | o ∈ iter (m := Part) (fun q => Part.some (next q).swap) p ∨
        o = diverge ∧ ¬ (iter (m := Part) (fun q => Part.some (next q).swap) p).Dom} :=
  Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Feedback.Graph.close_iter next diverge p

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Feedback.Graph

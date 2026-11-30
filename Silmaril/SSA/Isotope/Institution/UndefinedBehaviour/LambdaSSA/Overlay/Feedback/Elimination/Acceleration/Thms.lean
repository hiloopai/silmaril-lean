module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Thms
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Acceleration

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Feedback

open Silmaril.Isotope.LambdaSSA.UB.Overlay

universe u v w x

variable {κ : Type u} {R L : List (Ty κ)} {α : Type v} {σ : Type w}

abbrev Branch (run : Feedback.Run R L α σ) (source target : Feedback.Point R.length α σ) : Prop :=
  ∃ i a s, target = .block i a s ∧ run source = WithTop.some {Outcome.ret (Feedback.internal R L i) a s}

/-- Closing deterministic feedback is invariant under acceleration by
nonempty branch segments and equal terminal outcomes. -/
theorem close_eq_of_segments {C : Type x}
    (f g : Feedback.Run R L α σ) (point : C → Feedback.Point R.length α σ)
    (step : C → C ⊕ Outcome L.length α σ)
    (left : ∀ c, Feedback.close f (point c) = (step c).elim
      (fun d => Feedback.close f (point d)) (fun o => WithTop.some {o}))
    (right : ∀ c, Feedback.close g (point c) = (step c).elim
      (fun d => Feedback.close g (point d)) (fun o => WithTop.some {o}))
    (leftSegment : ∀ c d, step c = .inl d → Relation.TransGen (Branch f) (point c) (point d))
    (rightSegment : ∀ c d, step c = .inl d → Relation.TransGen (Branch g) (point c) (point d))
    (start : C) :
    Feedback.close f (point start) = Feedback.close g (point start) :=
  Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Feedback.close_eq_of_segments
    f g point step left right leftSegment rightSegment start

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Feedback

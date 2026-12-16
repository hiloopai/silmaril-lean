module

public import Silmaril.SSA.MorphismCompleteness.Rebase
public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Thms

import Silmaril.Proofs.SSA.MorphismCompleteness.BackEdge

/-!
# Effect assumptions for loops with one transition

A new C3 example over Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-morphism-grades.md`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Grades

open _root_.SSA Ref
open AssertionCompleteness (realize ControlEq)
open AssertionFlowcharts.PureLoop (Control)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty}
    (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)

/-- Two back edges may have completely different payload types. Both
loop bodies are projections. Their label promises discharge the second
guard of `fixSim` even if the total mediator has no predicates. -/
theorem loop_control (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (P : Assn I Γ) :
    Control sg e L (realize I (loop v)) (realize I (loop w)) P :=
  Proofs.loop_control sg e L v w P

open AssertionFlowcharts.PureLoop (Transition run)

/-- Arbitrary repeated pure updates, with potentially restrictive exits.
For this syntax it suffices to find any grade in each context whose
self-join has the three predicates. No order or weakening law is required. -/
theorem transition_control (hj : ∀ Δ, ∃ a : e.E Δ, e.fx (e.join a a) = Fx.one)
    {C : S.Ty} {K : LTyR I Γ (.arr C)} {P : Assn I Γ}
    {f : Transition Γ A C} {g : Transition Γ B C} {x : Tm S .pure Γ A} {y : Tm S .pure Γ B}
    (eq : EqReg K (realize I (run f x)) (realize I (run g y)) P) :
    Control sg e K (realize I (run f x)) (realize I (run g y)) P :=
  Proofs.transition_control sg e hj eq

end Silmaril.SSA.MorphismCompleteness.Grades

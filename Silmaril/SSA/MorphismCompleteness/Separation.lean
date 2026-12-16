module

public import Silmaril.SSA.MorphismCompleteness.Orbit

import Silmaril.Proofs.SSA.MorphismCompleteness.Separation

/-!
# All-partial C3 fails for a bare effect algebra

New results on Neel Krishnaswami's control rules in *ssa-v2* §6.4.
See `NOTICES/KrishnaswamiSSA` and the guide
`docs/projects/compilers/ssa-morphism-grades.md`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Counter

open _root_.SSA Ref
open scoped Conservativity.Uniformity
open AssertionCompleteness (realize)
open AssertionFlowcharts.PureLoop (Control)
open AssertionFlowcharts.Partial (language)
open Grades (blind update loop orbit)

variable {Γ : Ctx sig} {l : sig.LTy} {L : LTyR model Γ l} {P : Assn model Γ}
    {A B : sig.Ty} {f : Tm sig .pure (A :: Γ) A} {g : Tm sig .pure (B :: Γ) B}
    {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B} {γ : model.env Γ}

/-- Every control equation between two such loops preserves finiteness
of the orbit at each admitted environment. The types may differ. -/
theorem finite_iff_of_control
    (d : Control specs (blind model) L (realize model (update f v)) (realize model (update g w)) P)
    (p : PUnit.unit ∈ P.sat γ) :
    (orbit model f v γ).Finite ↔ (orbit model g w γ).Finite :=
  Proofs.finite_iff_of_control d p

/-- A proof equating a changing loop with a stationary one forces a
finite orbit. There is no assumption on the proof's intermediate terms. -/
theorem finite_of_control
    (d : Control specs (blind model) L (realize model (update f v)) (realize model (loop w)) P)
    (p : PUnit.unit ∈ P.sat γ) : (orbit model f v γ).Finite :=
  Proofs.finite_of_control d p

/-- At zero and successor the orbit is the entire infinite data sort. -/
theorem growing_orbit : orbit model next start .unit = Set.univ :=
  Proofs.growing_orbit

/-- Both endpoints have the required independent typings, in fact
at every grade of every effect algebra of this model. -/
theorem typed (e : EffAlg model) (ε : e.E []) :
    Der specs e (.reg .part .top (realize model growing) .top ε) ∧
    Der specs e (.reg .part .top (realize model stationary) .top ε) :=
  ⟨Grades.update_typed next start specs e .top .top ε,
   (Der.fix (M := .arr .unit .top .one) .stoup (.snd .stoup)).app .unit (Fx.one_le _)⟩

/-- Neither structural rules nor indirect uses of the fix rules can
prove the closed equation in the blind algebra. -/
theorem not_control :
    ¬ Control specs (blind model) .top (realize model growing) (realize model stationary) .top :=
  Proofs.not_control

/-- Failure of the existing all-partial proposition, even with empty
context, no exits, no actions and trivial assertions. -/
theorem not_C3At : ¬ (language sig).C3At [] .top world specs (blind model) :=
  Proofs.not_C3At

theorem not_C3 : ¬ (language sig).C3 world specs (blind model) :=
  fun h => not_C3At (h [] .top)

/-- Keep the full model class, oracle, chosen interpretation and
specifications fixed. Both designated identities promise nothing. -/
theorem depends_on_grades :
    (language sig).C3 world specs (Grades.sparse model) ∧ ¬ (language sig).C3 world specs (blind model) :=
  ⟨Grades.sparse_C3 world specs, not_C3⟩

end Silmaril.SSA.MorphismCompleteness.Counter

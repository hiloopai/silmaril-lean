module

public import Silmaril.SSA.MorphismCompleteness.Counter

import Silmaril.Proofs.SSA.MorphismCompleteness.RigidLabels

/-!
# When can a label change a counter?

New consequences of Neel Krishnaswami's pinned label typing and
simulation rules. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Counter

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

variable {Γ : Ctx sig} {l k : sig.LTy} {m : Mode} {L : LTyR model Γ l}
    {M : LTyR model Γ k} {t : RTm model Γ l (.lab k)}
    {γ : model.env Γ} {x : model.lab k} {y : model.lab l} {π : Pred}

/-- The counter interpretation validates all steps of the pinned calculus. -/
theorem sound {e : EffAlg model} {q : Judg model e} (d : Der specs e q) : q.Valid :=
  Proofs.sound d

/-- Both closed programs diverge in every interpretation of the signature. -/
theorem valid (i : AssertionCompleteness.Interpretation sig) :
    (AssertionFlowcharts.Partial.language sig).Valid i () growing stationary () :=
  Grades.update_valid next start i


/-- One promised predicate suffices, even on a single admitted argument.
The full typing calculus is allowed, including equations and changes of effect. -/
theorem size_preserved (d : Der specs (Grades.blind model) (.lab m L t M))
    (h : PUnit.unit ∈ M.at γ x) (p : (M.fx x).has π) (r : Returns (t.den γ x) y) :
    size l.erase y = size k.erase x :=
  Proofs.size_preserved d h p r

/-- Each bounded set of data is finite, even at nested product and sum sorts. -/
theorem finite_size (A : sig.Ty) (n : ℕ) : {x : model.ty A | size A x ≤ n}.Finite :=
  Proofs.finite_size A n

/-- In particular a total deterministic mediator has finite inverse
images on admitted inputs. This includes mediators with ghost code. -/
theorem finite_fiber {φ : Fx} (d : Der specs (Grades.blind model) (.lab m (L.set .one) t (M.set φ)))
    (p : φ.has π) (γ : model.env Γ) (y : model.lab l) :
    {x : model.lab k | PUnit.unit ∈ M.at γ x ∧ Returns (t.den γ x) y}.Finite :=
  Proofs.finite_fiber d p γ y

/-- Neither guard of direct simulation from the growing round to the
unit label can hold, for *any* total mediator whenever the source
contract admits 1. This result alone does not exclude indirect proofs. -/
theorem no_direct_simulation
    {B : LTyR model [] (.arr sort)} {C : LTyR model [] (.arr .unit)}
    {h : RTm model [] (.arr .unit) (.lab (.arr sort))} {φ ψ χ : Fx}
    (admitOne : PUnit.unit ∈ B.at .unit ⟨1⟩)
    (round : Der specs (Grades.blind model)
      (.lab m ((LTyR.prod .top B).set .one) (.lam (.app (.snd .stoup) next)) (B.set φ)))
    (med : Der specs (Grades.blind model) (.lab .tot (C.set .one) h (B.set χ))) :
    ¬ (χ.det ∨ (φ.det ∧ ψ.nb)) :=
  Proofs.no_direct_simulation admitOne round med

end Silmaril.SSA.MorphismCompleteness.Counter

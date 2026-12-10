module

public import Silmaril.Calculi.ForspTypedCategory.Observation.Defs
import Silmaril.Proofs.Calculi.ForspTypedCategory.Observation

/-! # Equations and refinements at typed interfaces -/

public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory

variable {A B : Interface} (f g : A ⟶ B)

/-- An equation about ground output stacks in this Forsp model is
equivalent to agreement of the typed actions on representable inputs. -/
theorem equation_iff (hg : B.stack.Ground) :
    (stackModel A B).Sat (.eq (eraseProgram f) (eraseProgram g)) ↔ SameStack f g :=
  Proofs.equation_iff f g hg

/-- Refinement implies equality in this view because both programs
are total and have a unique observation on the same domain. -/
theorem refinement_iff (hg : B.stack.Ground) :
    (stackModel A B).Sat (.le (eraseProgram f) (eraseProgram g)) ↔ SameStack f g :=
  Proofs.refinement_iff f g hg

/-- Refinement of full stores implies equivalence under every compatible
typed continuation. The intermediate interface may contain functions. -/
theorem full_refinement
    (h : (stackModel A B).full.Sat (.le (eraseProgram f) (eraseProgram g))) (z : Realization A) :
    Indistinguishable f g z.store :=
  Proofs.full_refinement f g h z

theorem visible_of_full_refinement
    (h : (stackModel A B).full.Sat (.le (eraseProgram f) (eraseProgram g)))
    (z : Realization A) (hb : VisibleGround B) :
    Agree B (semantics.map f z.point) (semantics.map g z.point) :=
  (visible_iff f g z.related hb).mpr (full_refinement f g h z)

end Silmaril.Calculi.ForspTypedCategory

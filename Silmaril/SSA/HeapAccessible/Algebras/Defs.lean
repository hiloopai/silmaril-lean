module

public import Silmaril.SSA.HeapAccessible.Thms
public import Silmaril.SSA.HeapLocal.Coequalizer.Thms
public import Silmaril.SSA.HigherEEC.AlgebraSums
public import Mathlib.CategoryTheory.Presentable.Adjunction

/-! # Colimits of algebras for the two local heap monads -/

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
open HeapLocal HeapLocal.Algebra
variable (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool)

/-- Apply the free functor to the small family of tuple probes. -/
noncomputable abbrev freeProbes : ObjectProperty (Alg A H b) :=
  ObjectProperty.ofObj (fun s : Shape A H => Free b (probe s))

/-- The forgetful functor creates filtered colimits. No algebra coequalizers are used here. -/
@[instance_reducible] noncomputable def createsFiltered (J : Type) [SmallCategory J] [IsFiltered J] :
    CreatesColimitsOfShape J (Algebra.forget A H b) :=
  letI := preservesFiltered A H b
  CategoryTheory.Monad.forgetCreatesColimitsOfShape

/-- Existing algebra coequalizers and coproducts give all small colimits. -/
theorem hasAlgebraColimits : HasColimitsOfSize.{0, 0} (Alg A H b) := by
  have := hasColimits A H
  have := HigherEEC.Structural.algebraSums.{1, 0, 0} (monadOver A H b)
  exact has_colimits_of_hasCoequalizers_and_coproducts

end Silmaril.SSA.HeapAccessible

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.EntryLet.Obstruction.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.Defs

/-! # Failure of categorical reflection for standard Paper -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.EntryLetObstruction

open WithAdministrativeReturns.WithGuardedTablePacking (Valid)

/-- Moving the entry request across the two-label table is valid in every
locally small coherent shared-tensor, central-unit strong Elgot Freyd model.
The guarded endpoints give different arrows in the standard `Paper.TypeCategory`
at the singleton Unit input and singleton Unit exit. -/
theorem flatRequest_valid_and_arrow_ne_moved :
    Valid flatRequest_typed.hasType movedRequest_typed.hasType ∧
      TypeCategory.ofRegion flatRequest_typed ≠ TypeCategory.ofRegion movedRequest_typed :=
  ⟨fun J _ _ M _ _ shared => flatRequest_denoteRegion_eq J M shared, flatRequest_arrow_ne_moved⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.EntryLetObstruction

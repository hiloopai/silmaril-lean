module

public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-! # A two-row local CFG

At capture `[A]` with ordered outer exits `[A]`, the local labels are `[A, A]`.
The entry jumps to row 0 with the capture. Row 0 forwards its parameter to
row 1. Row 1 ignores its parameter and leaves through outer exit 0 (label 2)
with the capture. The two rows are distinct and use both kinds of target.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.CfgExample

universe v

variable {Φ : Type v}

/-- Row 0 jumps to local label 1; row 1 leaves with the capture through the outer exit. -/
def rows : Fin 2 → Region Φ :=
  Fin.cases (.br 1 (.var 0)) (fun _ => .br 2 (.var 1))

/-- The entry jumps to local label 0 with the capture. -/
def twoRows : Region Φ := .cfg (.br 0 (.var 0)) 2 rows

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.CfgExample

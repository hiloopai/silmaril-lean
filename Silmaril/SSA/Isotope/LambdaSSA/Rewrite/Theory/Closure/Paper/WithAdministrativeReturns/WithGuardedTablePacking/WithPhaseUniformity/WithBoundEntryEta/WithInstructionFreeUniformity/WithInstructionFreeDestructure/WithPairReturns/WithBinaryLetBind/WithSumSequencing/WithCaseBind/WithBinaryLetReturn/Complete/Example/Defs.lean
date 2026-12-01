module

public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-! # A nested local CFG

At capture `[A]` with outer exits `[A]`, the outer CFG has one block. Its
entry enters that block with the capture. The block is itself a two-row CFG:
its entry jumps to row 0, row 0 forwards its parameter to row 1, and row 1
leaves both CFGs through the outer exit (label 3) with the inner capture.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CompleteExample

universe v

variable {Φ : Type v}

/-- The two rows of the inner CFG, at labels `[row 0, row 1, outer block, outer exit]`. -/
def innerRows : Fin 2 → Region Φ :=
  Fin.cases (.br 1 (.var 0)) (fun _ => .br 3 (.var 1))

/-- The inner two-row CFG. -/
def inner : Region Φ := .cfg (.br 0 (.var 0)) 2 innerRows

/-- The outer one-block CFG whose block is the inner CFG. -/
def nested : Region Φ := .cfg (.br 0 (.var 0)) 1 (fun _ => inner)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CompleteExample

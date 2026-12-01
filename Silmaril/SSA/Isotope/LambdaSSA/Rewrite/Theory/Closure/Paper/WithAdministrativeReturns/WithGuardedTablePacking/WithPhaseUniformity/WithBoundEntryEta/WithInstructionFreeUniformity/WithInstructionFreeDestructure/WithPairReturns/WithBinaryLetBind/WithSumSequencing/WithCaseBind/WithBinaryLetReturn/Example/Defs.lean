module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example.Defs

/-! # Returned effectful case and binary-let terms

Both fixtures use the `Dispatch` signature at the capture `[unit, Y]`.
`choose` cases on `pick` applied to the newest capture. The left arm pairs
an `emit` on the payload with the older capture `Y`; the right arm pairs the
payload with `Y`. `chooseRegion` is its return distributed over the arms.
`swapCalls` destructures a pair of an `emit` and a nested `emit` on a
computed operand, then swaps the fields. `swapRegion` destructures the same
pair in the region and returns the swapped fields from the body.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example (Dispatch)

def choose : Tm Dispatch :=
  .case (.op .pick (.var 0)) (.pair (.op .emit (.var 0)) (.var 2)) (.pair (.var 0) (.var 2))

def chooseRegion : Region Dispatch :=
  .case (.op .pick (.var 0)) (.let₁ (.pair (.op .emit (.var 0)) (.var 2)) (.br 0 (.var 0)))
    (.let₁ (.pair (.var 0) (.var 2)) (.br 0 (.var 0)))

/-- The pair evaluates `emit` on the newest capture, then `emit` twice on it. -/
def emitPair : Tm Dispatch := .pair (.op .emit (.var 0)) (.op .emit (.op .emit (.var 0)))

def swapCalls : Tm Dispatch := .let₂ emitPair (.pair (.var 0) (.var 1))

def swapRegion : Region Dispatch := .let₂ emitPair (.let₁ (.pair (.var 0) (.var 1)) (.br 0 (.var 0)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example

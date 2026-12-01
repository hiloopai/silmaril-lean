module

public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-! # Two calls on two distinct captures in both orders

At capture `[Y, X]`, `firstThenSecond` calls `p` on `X` and then `q` on
`Y`. `secondThenFirst` calls `q` on `Y` first. Both return the result of `q`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.Example

universe v
variable {Φ : Type v}

def firstThenSecond (p q : Φ) : Region Φ :=
  .let₁ (.op p (.var 1)) (.let₁ (.op q (.var 1)) (.br 0 (.var 0)))

def secondThenFirst (p q : Φ) : Region Φ :=
  .let₁ (.op q (.var 0)) (.let₁ (.op p (.var 2)) (.br 0 (.var 1)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.Example

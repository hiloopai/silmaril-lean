module

public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-! # Destructuring a pair of calls on two captures

At capture `[Y, X]`, `letTwo` destructures `(p X, q Y)` and returns
`(b, (a, X))`. That return reads both fields in binder order and the older
capture `X`. `sequenced` binds the two calls one after the other.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example

universe v
variable {Φ : Type v}

def letTwo (p q : Φ) : Region Φ :=
  .let₂ (.pair (.op p (.var 1)) (.op q (.var 0))) (.br 0 (.pair (.var 0) (.pair (.var 1) (.var 3))))

def sequenced (p q : Φ) : Region Φ :=
  .let₁ (.op p (.var 1)) (.let₁ (.op q (.var 1)) (.br 0 (.pair (.var 0) (.pair (.var 1) (.var 3)))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example

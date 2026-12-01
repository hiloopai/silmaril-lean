module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Defs

/-! # Return-or-repeat targets of the ordered exits of a local CFG -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

universe v

variable {Φ : Type v}

/-- The return-or-repeat target of the `j`th ordered label of `K ++ M`, where
`K` lists the `k` local labels. A local label repeats with the capture `t`
paired with its tag in `packedExitType K`. An outer label returns its tag in
`packedExitType M`. The payload is variable zero. -/
def routed (t : Tm Φ) (k j : Nat) : Region Φ :=
  if j < k then .br 0 (.inr (.pair t (packedExitArg j (.var 0))))
  else .br 0 (.inl (packedExitArg (j - k) (.var 0)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

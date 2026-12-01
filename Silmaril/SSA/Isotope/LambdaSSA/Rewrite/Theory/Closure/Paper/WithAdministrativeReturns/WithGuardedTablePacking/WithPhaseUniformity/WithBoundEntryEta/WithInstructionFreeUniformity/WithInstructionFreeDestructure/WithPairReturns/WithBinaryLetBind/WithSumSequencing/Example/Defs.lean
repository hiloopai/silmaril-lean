module

public import Silmaril.SSA.Isotope.LambdaSSA.Defs
public import Silmaril.SSA.Isotope.Types.Defs

/-! # Computed injection and empty elimination on captured calls

`injectedPair` injects the pair `(p X, q Y)` of calls on two captures.
`boundInjectedPair` binds that pair once and injects the variable. The
fixture signature `Stop` has one call from `unit` to `empty`.
`abortCall` eliminates its result through the second of two ordered exits,
and `boundAbort` binds it first.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example

universe u v
variable {Φ : Type v}

def injectedPair (p q : Φ) : Region Φ :=
  .br 0 (.inl (.pair (.op p (.var 1)) (.op q (.var 0))))

def boundInjectedPair (p q : Φ) : Region Φ :=
  .let₁ (.pair (.op p (.var 1)) (.op q (.var 0))) (.br 0 (.inl (.var 0)))

/-- One effectful instruction from `unit` to `empty`. -/
inductive Stop : Type where
  | stop

instance {τ : Type u} [TypeFormers τ] : HasTy Stop τ := ⟨fun _ => Silmaril.unit, fun _ => Silmaril.empty⟩
instance : HasEff Stop Bool := ⟨fun _ => true⟩

def abortCall : Region Stop := .br 1 (.abort (.op .stop (.var 0)))

def boundAbort : Region Stop := .let₁ (.op .stop (.var 0)) (.let₁ (.abort (.var 0)) (.br 1 (.var 0)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example

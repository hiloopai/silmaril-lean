module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BinaryLetBind.Defs

/-! # Opt-in binary-let binding over the pair-return closure

The seeds are those of `WithPairReturns` and the region form of the
`let₂-bind` rule, `BinaryLetBind.Step`:
`let₂ a r ≈ let₁ a (let₂ (var 0) r)`, where the scrutinee is evaluated once.
`BinaryLetBind.Step.denotes` already proves the rule sound in every model.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind

open Paper.Extension.Singleton (ofType packedBoundArrow)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

def presentation : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe :=
  ⟨fun Γ r s L => (WithPairReturns.presentation pe).seed Γ r s L ∨ BinaryLetBind.Step Γ r s L,
    fun h => Or.inl ((WithPairReturns.presentation pe).includesJoined h)⟩

abbrev Eqv := (presentation (τ := τ) (Φ := Φ) pe).Eqv

abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶ ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind

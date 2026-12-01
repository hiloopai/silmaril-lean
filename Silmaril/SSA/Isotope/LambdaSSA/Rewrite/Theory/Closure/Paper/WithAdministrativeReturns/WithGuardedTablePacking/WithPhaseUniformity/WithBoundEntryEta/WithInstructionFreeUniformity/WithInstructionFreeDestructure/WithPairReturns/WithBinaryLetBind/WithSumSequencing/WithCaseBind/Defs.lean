module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.Defs

/-! # Opt-in case-to-bind conversion over sum sequencing

The only new seed is the existing Fig. 19 conversion
`Paper.WithCaseBind.Step`: `case a l r ≈ let₁ a (boundCase l r)` for
value-branch arms. It evaluates the scrutinee once and selects the arm from
the bound sum. Its soundness, `Paper.WithCaseBind.step_denotes`, holds in
every coherent model, so the extension remains sound for the unchanged
`Valid`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

open Paper.Extension.Singleton (ofType packedBoundArrow)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

def presentation : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe :=
  ⟨fun Γ r s L => (WithSumSequencing.presentation pe).seed Γ r s L ∨
      Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.Step Γ r s L,
    fun h => Or.inl ((WithSumSequencing.presentation pe).includesJoined h)⟩

abbrev Eqv := (presentation (τ := τ) (Φ := Φ) pe).Eqv

abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶ ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

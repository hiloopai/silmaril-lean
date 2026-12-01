module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithPairReturns.Defs

/-! # Opt-in left-to-right pair returns over the destructure closure

The seeds are those of `WithInstructionFreeDestructure` and the single
pair-return rule `returnOnce (pair a b) ≈ pairSequence a b` of
`Paper.WithPairReturns`: evaluate `a`, then `b` in the original context,
then return the pair. The relation is the same least closure under typed
instruction-free uniformity.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

open Paper.Extension.Singleton (ofType packedBoundArrow)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- Add the pair-return rule to the destructure presentation. -/
def presentation : Presentation (τ := τ) (Φ := Φ) pe :=
  ⟨fun Γ r s L => (WithInstructionFreeDestructure.presentation pe).seed Γ r s L ∨
      Paper.WithPairReturns.Step Γ r s L,
    fun h => Or.inl ((WithInstructionFreeDestructure.presentation pe).includesJoined h)⟩

abbrev Eqv := (presentation (τ := τ) (Φ := Φ) pe).Eqv

/-- The packed arrow at an arbitrary exactly typed input and ordered exit. -/
abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶ ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

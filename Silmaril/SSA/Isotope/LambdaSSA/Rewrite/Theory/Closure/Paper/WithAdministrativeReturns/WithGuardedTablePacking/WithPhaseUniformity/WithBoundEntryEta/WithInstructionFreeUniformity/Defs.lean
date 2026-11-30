module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Uniformity.Defs

/-! # The joined LambdaSSA presentation with instruction-free uniformity -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity

open CategoryTheory
open Paper.Extension.Singleton (ofType packedBoundArrow)
open Paper.Extension.Singleton.Uniformity (Least InstructionFreeReturn)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- Opt-in least contextual closure of the joined seeds under uniformity
for instruction-free returns. The typed square can use the same closure. -/
abbrev Eqv := Least (Step (τ := τ) (Φ := Φ) pe) InstructionFreeReturn

/-- The packed arrow at an arbitrary exactly typed input and ordered exit interface. -/
abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶
      ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity

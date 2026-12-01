module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Defs

/-! # The remaining syntactic premise of chosen packed readback -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open Paper.Extension.Singleton.Generation (Generated)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- Open goal: every packed arrow of an exactly typed region, at any input
context and ordered exit list, lies in the closure of the singleton
generators under composition, inverses, copair, whiskering and guarded
feedback. -/
def Task.packedGeneration : Prop :=
  ∀ {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L),
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hr)

/-- Realize a singleton region `q : [packedInputType Γ] → [packedExitType L]`
at the original interface: decode the tagged exit to its ordered label, then
substitute the input record assembled from the variables of `Γ`. -/
def unpacked (Γ : VCtx τ) (L : LCtx τ) (q : Region Φ) : Region Φ :=
  (q.lsubst (fun _ => unpackExits L)).unpackInputs Γ

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

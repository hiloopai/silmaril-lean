module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Destructure.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Categorical.Defs

/-! # Per-witness packed readback in a chosen model

`RegionReadback p hr f` says that one exact region witness `f` of the
chosen model of the presentation `p` is the packed arrow of the region,
through the input record and ordered exit comparisons. The packed arrow
depends only on the region and its interface, so two witnesses with readback
at the same typed region are equal. The predicate needs neither typing
coherence nor free codes.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback

open CategoryTheory CategoryTheory.Limits
open Paper.Extension.Singleton (packedBoundArrow)
open Semantics.Categorical

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts

/-- The witness `f` of `hr` reads back to the packed arrow of the region. -/
def RegionReadback {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L)
    (f : (Values.Presented.inclusion p).obj (ctxObj (Values.Presented.typeModel p) Γ) ⟶
      (Values.Presented.inclusion p).obj (labelObj (Values.Presented.typeModel p) L)) : Prop :=
  packedBoundArrow p.Eqv hr =
    (Values.Presented.inclusion p).map (inputRecordIso (Values.Presented.typeModel p) Γ).inv ≫ f ≫
      (Values.Presented.inclusion p).map (packLabel (Values.Presented.typeModel p) L)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback

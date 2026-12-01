module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Categorical.Defs

/-! # Per-witness packed readback in the chosen model

The existing readback route assumes typing coherence of the chosen model and
then reads back generated packed arrows. Over arbitrary type formers, typing
coherence is not a theorem about all models (see `Categorical.Cardinal`).
This premise asks for readback of every exact witness of the chosen model
instead. It mentions neither generation nor free codes.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Semantics.Categorical

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc" => Values.Presented.inclusion (P)
set_option hygiene false in
local notation "M" => Values.Presented.typeModel (P)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta (Eqv (τ := τ) (Φ := Φ) pe)) :=
  ⟨(P).includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

/-- Open goal: at every exact input context and ordered exit list, every
exact region witness of the chosen model is the packed arrow, through the
input record and ordered exit comparisons. -/
def Task.witnessReadback : Prop :=
  letI := valueDistributive (τ := τ) (Φ := Φ) pe
  letI := strongElgot (τ := τ) (Φ := Φ) pe
  letI := Values.Presented.instructions (P)
  ∀ {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L)
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)},
    RegionDenotes (inc) (M) hr f →
      pack pe hr = (inc).map (inputRecordIso (M) Γ).inv ≫ f ≫ (inc).map (packLabel (M) L)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

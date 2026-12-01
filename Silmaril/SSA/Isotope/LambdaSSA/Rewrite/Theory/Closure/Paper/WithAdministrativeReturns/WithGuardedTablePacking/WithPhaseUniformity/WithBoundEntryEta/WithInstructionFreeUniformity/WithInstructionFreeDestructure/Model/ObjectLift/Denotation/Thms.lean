module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.ObjectLift.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ObjectLift.Derivations

/-! # Structural denotation across the chosen LambdaSSA object lift -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Semantics.Categorical
open Values.Presented (valueCartesian valueHasFiniteCoproducts valueBraided)

universe w

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "S" => Eqv (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc₁" => inclusion (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc₀" => Values.Presented.inclusion P
set_option hygiene false in
local notation "M₁" => typeModel (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "M₀" => Values.Presented.typeModel P

attribute [local instance] uliftCategory valueCartesian valueHasFiniteCoproducts valueBraided
  WithInstructionFreeDestructure.valueDistributive WithInstructionFreeDestructure.strongElgot

local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨(P).includesUnitEta⟩

attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

open CategoryTheory.FreydCategory.ObjectLift (cartesian symmetric premonoidal symmetricPremonoidal
  finiteCoproducts monoidalDistributive premonoidalDistributive iteration elgot)

attribute [local instance] cartesian symmetric premonoidal symmetricPremonoidal finiteCoproducts
  monoidalDistributive premonoidalDistributive iteration elgot

attribute [local instance] ObjectLift.strongElgot ObjectLift.instructions Values.Presented.instructions

/-- The same typed region has corresponding structural denotation witnesses in
both chosen models. The comparison preserves the ordered exit coproduct. -/
theorem regionDenotes_iff {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ}
    {h : Region.HasType Γ r L} {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj (labelObj M₁ L)} :
    RegionDenotes inc₁ M₁ h f ↔ RegionDenotes inc₀ M₀ h (regionHomEquiv pe Γ L f) :=
  ⟨Derivations.region_down pe, fun d => (Equiv.symm_apply_apply _ f) ▸ Derivations.region_up pe d⟩

/-- Typing coherence is equivalent in the original model and its object lift. -/
theorem regionTypingCoherent_iff :
    RegionTypingCoherent (Φ := Φ) inc₁ M₁ ↔ RegionTypingCoherent (Φ := Φ) inc₀ M₀ :=
  Derivations.coherence_iff pe

/-- Instantiate the unchanged validity quantifier using coherence of the
original chosen model, and compare the original denotations. -/
theorem denote_eq_of_valid_original
    (coherent : RegionTypingCoherent (Φ := Φ) inc₀ M₀)
    {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) (h : Valid hr hs) :
    denoteRegion inc₀ M₀ hr = denoteRegion inc₀ M₀ hs :=
  Derivations.original_valid pe coherent hr hs h

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift

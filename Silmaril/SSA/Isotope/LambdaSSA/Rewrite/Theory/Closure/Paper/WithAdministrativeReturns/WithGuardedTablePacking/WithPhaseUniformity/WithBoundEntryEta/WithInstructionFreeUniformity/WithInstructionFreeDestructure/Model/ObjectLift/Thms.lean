module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.ObjectLift.Defs
public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Thms

/-! # Exact-universe model for small LambdaSSA syntax -/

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

attribute [local instance] uliftCategory valueCartesian valueHasFiniteCoproducts valueBraided
  WithInstructionFreeDestructure.valueDistributive WithInstructionFreeDestructure.strongElgot

local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨(P).includesUnitEta⟩

attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

open CategoryTheory.FreydCategory.ObjectLift (cartesian symmetric premonoidal symmetricPremonoidal
  finiteCoproducts monoidalDistributive premonoidalDistributive iteration elgot)

attribute [local instance] cartesian symmetric premonoidal symmetricPremonoidal finiteCoproducts
  monoidalDistributive premonoidalDistributive iteration elgot

/-- Lift the chosen strong Elgot structure at the exact universes used by `Valid`. -/
noncomputable abbrev strongElgot : StrongElgotFreydCategory inc₁ :=
  CategoryTheory.FreydCategory.ObjectLift.strongElgot (Values.Presented.inclusion P)

attribute [local instance] strongElgot instructions

theorem centralUnit : FreydCategory.CentralUnit inc₁ :=
  letI := WithInstructionFreeDestructure.centralUnit (τ := τ) (Φ := Φ) pe
  CategoryTheory.FreydCategory.ObjectLift.centralUnit (Values.Presented.inclusion P)

theorem sharedTensor (X Y : Values₁ (τ := τ) (Φ := Φ) pe) :
    ∃ h : (inc₁).obj X ⊗ (inc₁).obj Y = (inc₁).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := inc₁) X Y = eqToIso h := by
  obtain ⟨h, e⟩ := WithInstructionFreeDestructure.sharedTensor pe X.down Y.down
  exact ⟨congrArg ULift.up h,
    CategoryTheory.FreydCategory.ObjectLift.sharedTensor (Values.Presented.inclusion P) X Y h e⟩

/-- Small syntax instantiates the unchanged validity quantifier as soon as
its lifted chosen model has region-typing coherence. -/
theorem denote_eq_of_valid
    (coherent : RegionTypingCoherent (Φ := Φ) inc₁ (typeModel pe))
    {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Valid hr hs) :
    denoteRegion inc₁ (typeModel pe) hr = denoteRegion inc₁ (typeModel pe) hs := by
  let := centralUnit (τ := τ) (Φ := Φ) pe
  let := coherent
  exact h inc₁ (typeModel pe) (sharedTensor pe)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.ObjectLift.Defs
public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Thms

/-! # Exact-universe model for small LambdaSSA syntax of a presentation

The chosen model of any presentation whose distributor has an
instruction-free return representative lifts its objects to `Type 1` and
keeps its homs. The lift instantiates the unchanged `Valid` quantifier.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.ObjectLift

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Semantics.Categorical
open Values.Presented (valueCartesian valueHasFiniteCoproducts valueBraided)

universe w

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)
  [hd : Fact (DistributorReturns p)]

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "inc₁" => inclusion p

attribute [local instance] uliftCategory valueCartesian valueHasFiniteCoproducts valueBraided

/-- The distributive value tensor of the original chosen model. -/
theorem originalDistributive : DistributiveTensor (ValueCategory p) :=
  Values.Presented.valueDistributive p hd.out

attribute [local instance] originalDistributive


local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨p.includesUnitEta⟩

attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

/-- The strong Elgot Freyd fields of the original chosen model. -/
@[instance_reducible]
noncomputable def originalStrongElgot : StrongElgotFreydCategory (Values.Presented.inclusion p) :=
  strongElgotOfDistributorReturns p hd.out

attribute [local instance] originalStrongElgot

open CategoryTheory.FreydCategory.ObjectLift (cartesian symmetric premonoidal symmetricPremonoidal
  finiteCoproducts monoidalDistributive premonoidalDistributive iteration elgot)

attribute [local instance] cartesian symmetric premonoidal symmetricPremonoidal finiteCoproducts
  monoidalDistributive premonoidalDistributive iteration elgot

/-- Lift the chosen strong Elgot structure at the exact universes used by `Valid`. -/
noncomputable abbrev strongElgot : StrongElgotFreydCategory inc₁ :=
  CategoryTheory.FreydCategory.ObjectLift.strongElgot (Values.Presented.inclusion p)

attribute [local instance] strongElgot instructions

theorem centralUnit : FreydCategory.CentralUnit inc₁ :=
  letI := Values.Presented.centralUnit p hd.out
  CategoryTheory.FreydCategory.ObjectLift.centralUnit (Values.Presented.inclusion p)

theorem sharedTensor (X Y : Values₁ p) :
    ∃ h : (inc₁).obj X ⊗ (inc₁).obj Y = (inc₁).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := inc₁) X Y = eqToIso h := by
  obtain ⟨h, e⟩ := Values.Presented.sharedTensor p hd.out X.down Y.down
  exact ⟨congrArg ULift.up h,
    CategoryTheory.FreydCategory.ObjectLift.sharedTensor (Values.Presented.inclusion p) X Y h e⟩

/-- Small syntax instantiates the unchanged validity quantifier as soon as
its lifted chosen model has region-typing coherence. -/
theorem denote_eq_of_valid
    (coherent : RegionTypingCoherent (Φ := Φ) inc₁ (typeModel p))
    {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Valid hr hs) :
    denoteRegion inc₁ (typeModel p) hr = denoteRegion inc₁ (typeModel p) hs := by
  let := centralUnit p
  let := coherent
  exact h inc₁ (typeModel p) (sharedTensor p)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.ObjectLift

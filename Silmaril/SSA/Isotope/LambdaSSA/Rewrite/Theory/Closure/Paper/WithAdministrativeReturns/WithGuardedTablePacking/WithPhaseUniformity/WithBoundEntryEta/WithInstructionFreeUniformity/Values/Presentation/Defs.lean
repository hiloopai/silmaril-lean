module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.Distributor.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.StructuralValues.Freyd.Iteration.Coherence.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds

/-! # Chosen values for the instruction-free uniformity quotient -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented

open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.ValueCoproducts
open Paper.Extension.Singleton.Uniformity
open CfgEta.TypeCategory (returnRegion_typed)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
local notation "Q" => Paper.Extension.Singleton.TypeCategory S
local notation "π" => Paper.Extension.Singleton.projection S

/-- Use the existing purity judgment with every instruction marked impure. -/
abbrev noInstructions : HasEff Φ Bool := ⟨fun _ => true⟩

/-- Projected instruction-free returns with the copying and discard certificates
used by the existing Cartesian category of certified returns. -/
abbrev HomProperty : MorphismProperty Q := @DiscardPreservingReturn τ _ Φ _ S Bool noInstructions false
abbrev ValueCategory := WideSubcategory (HomProperty p)
/-- Include the chosen value arrows into the same computation quotient. -/
abbrev inclusion : ValueCategory p ⥤ Q :=
  wideSubcategoryInclusion _

set_option hygiene false in
local notation "Val" => ValueCategory p
set_option hygiene false in
local notation "inc" => inclusion p

local instance : HasEff Φ Bool := noInstructions

noncomputable abbrev valueCartesian : CartesianMonoidalCategory Val :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, discardPreservingUnitIsTerminal S false p.includesUnitEta⟩
    (fun A B => ⟨discardPreservingFan S false (by exact ChosenInstructionFreeSeeds.includeProjection p)
      A.obj.as B.obj.as, discardPreservingBinaryFanIsLimit S false A.obj.as B.obj.as
        (by exact ChosenInstructionFreeSeeds.includeProjection p)⟩)

theorem copairPure : CopairPure S false :=
  Paper.WithCaseReturns.copairPure_of_includesCaseReturn false S (ChosenInstructionFreeSeeds.includeCase p)

theorem valueHasFiniteCoproducts : HasFiniteCoproducts Val :=
  ValueCoproducts.valueHasFiniteCoproducts S false (copairPure p)

theorem inclusionPreservesFiniteCoproducts : PreservesFiniteCoproducts inc :=
  ValueCoproducts.valuePreservesFiniteCoproducts S false (copairPure p)

noncomputable abbrev valueBraided [CartesianMonoidalCategory Val] : BraidedCategory Val :=
  BraidedCategory.ofCartesianMonoidalCategory

attribute [local instance] valueCartesian valueHasFiniteCoproducts

local notation "Obj" => Paper.Extension.Singleton.ofType S

/-- Instruction-free value distributivity requires the inverse of the retained-sum comparison. -/
def DistributorReturns : Prop :=
  ∀ X A B : τ, HomProperty p
    (((π).mapIso (Paper.RetainedCase.distributorIso X A B)).hom)

@[instance_reducible] noncomputable def typeModel : TypeModel τ Val where
  obj A := ⟨Obj A⟩
  productIso _ _ := Iso.refl _
  unitIso := Iso.refl _
  coprodIso A B := (valueSumIsColimit S false (copairPure p) A B).coconePointUniqueUpToIso
    (colimit.isColimit _)
  emptyIsInitial := ValueCoproducts.valueEmptyIsInitial S false

/-- Interpret each instruction by its original projected primitive return. -/
@[instance_reducible] def instructions : InstructionModel inc (typeModel p) Φ where
  denote opcode := (π).map (Paper.TypeCategory.primitiveReturn opcode)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented

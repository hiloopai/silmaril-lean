module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Defs

/-! # Chosen values for the instruction-free uniformity quotient -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.ValueCoproducts
open Paper.Extension.Singleton.Uniformity
open CfgEta.TypeCategory (returnRegion_typed)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "S" => (Eqv (τ := τ) (Φ := Φ) pe)
local notation "Q" => Paper.Extension.Singleton.TypeCategory S
local notation "π" => Paper.Extension.Singleton.projection S

/-- Use the existing purity judgment with every instruction marked impure. -/
abbrev noInstructions : HasEff Φ Bool := Presented.noInstructions

set_option hygiene false in
local notation "p" => Presentation.joined (τ := τ) (Φ := Φ) pe

abbrev HomProperty : MorphismProperty Q := Presented.HomProperty p
abbrev ValueCategory := Presented.ValueCategory p
abbrev inclusion : ValueCategory (τ := τ) (Φ := Φ) pe ⥤ Q := Presented.inclusion p

noncomputable abbrev valueCartesian : CartesianMonoidalCategory (ValueCategory (τ := τ) (Φ := Φ) pe) :=
  Presented.valueCartesian p

local instance : HasEff Φ Bool := noInstructions

theorem copairPure : CopairPure S false := Presented.copairPure p
theorem valueHasFiniteCoproducts : HasFiniteCoproducts (ValueCategory (τ := τ) (Φ := Φ) pe) :=
  Presented.valueHasFiniteCoproducts p

theorem inclusionPreservesFiniteCoproducts : PreservesFiniteCoproducts (inclusion (τ := τ) (Φ := Φ) pe) :=
  Presented.inclusionPreservesFiniteCoproducts p

noncomputable abbrev valueBraided [CartesianMonoidalCategory (ValueCategory (τ := τ) (Φ := Φ) pe)] :
    BraidedCategory (ValueCategory (τ := τ) (Φ := Φ) pe) :=
  Presented.valueBraided p

attribute [local instance] valueCartesian valueHasFiniteCoproducts

abbrev DistributorReturns : Prop := Presented.DistributorReturns p

noncomputable abbrev typeModel : TypeModel τ (ValueCategory (τ := τ) (Φ := Φ) pe) :=
  Presented.typeModel p

abbrev instructions : InstructionModel (inclusion (τ := τ) (Φ := Φ) pe) (typeModel pe) Φ :=
  Presented.instructions p

end Values

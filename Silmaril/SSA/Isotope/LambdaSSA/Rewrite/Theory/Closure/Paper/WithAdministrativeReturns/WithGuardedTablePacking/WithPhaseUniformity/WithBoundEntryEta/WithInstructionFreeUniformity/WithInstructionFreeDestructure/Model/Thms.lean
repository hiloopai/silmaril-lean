module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructure

/-! # Chosen strong Elgot Freyd fields for instruction-free destructure returns -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Values.Presented
open CfgEta.TypeCategory (returnRegion)
open CfgEta.TypeCategory.Retained (distributorRegion)
open Paper.WithCaseReturns (distributorTerm)
open Paper.Extension.Singleton
open Semantics.Categorical

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe
local notation "S" => Presentation.Eqv P
local notation "Val" => ValueCategory P
local notation "inc" => inclusion P

local infixr:70 " ×ₜ " => Silmaril.product
local infixr:65 " ⊕ₜ " => Silmaril.coprod

/-- The instruction-free distributor term represents the guarded distributor
at every retained type and both summand types. -/
theorem distributor_return (X A B : τ) :
    Eqv pe [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructure.distributor_return pe X A B

theorem distributorReturns : DistributorReturns P :=
  distributorReturns_of_rewrite P (distributor_return pe)

attribute [local instance] valueCartesian valueBraided valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨(P).includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

/-- The chosen value category distributes over its finite coproducts. -/
theorem valueDistributive : DistributiveTensor Val :=
  Values.Presented.valueDistributive P (distributorReturns pe)

/-- Install the strong Elgot Freyd fields on the chosen value inclusion. -/
@[instance_reducible]
noncomputable def strongElgot :
    letI := valueDistributive (τ := τ) (Φ := Φ) pe
    StrongElgotFreydCategory inc :=
  strongElgotOfDistributorReturns P (distributorReturns pe)

theorem centralUnit :
    letI := valueDistributive (τ := τ) (Φ := Φ) pe
    letI := strongElgot (τ := τ) (Φ := Φ) pe
    FreydCategory.CentralUnit inc :=
  Values.Presented.centralUnit P (distributorReturns pe)

theorem sharedTensor (X Y : Val) :
    letI := valueDistributive (τ := τ) (Φ := Φ) pe
    letI := strongElgot (τ := τ) (Φ := Φ) pe
    ∃ h : (inc).obj X ⊗ (inc).obj Y = (inc).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := inc) X Y = eqToIso h :=
  Values.Presented.sharedTensor P (distributorReturns pe) X Y

section ExactValidity

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] [HasEff Ψ ε]
  {Δ : VCtx T} {K : LCtx T} {p q : Region Ψ}

set_option hygiene false in
local notation "P₁" => presentation (τ := T) (Φ := Ψ) pe

/-- At the exact object and hom universes, region-typing coherence is the
remaining assumption for applying the advertised quantifier. -/
theorem denote_eq_of_valid
    (coherent :
      letI := valueDistributive (τ := T) (Φ := Ψ) pe
      letI := strongElgot (τ := T) (Φ := Ψ) pe
      letI := instructions P₁
      RegionTypingCoherent (Φ := Ψ) (inclusion P₁) (typeModel P₁))
    (hp : HasType Δ p K) (hq : HasType Δ q K) (h : Valid hp hq) :
    letI := valueDistributive (τ := T) (Φ := Ψ) pe
    letI := strongElgot (τ := T) (Φ := Ψ) pe
    letI := instructions P₁
    denoteRegion (inclusion P₁) (typeModel P₁) hp = denoteRegion (inclusion P₁) (typeModel P₁) hq :=
  Values.Presented.denote_eq_of_valid P₁ (distributorReturns pe) coherent hp hq h

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

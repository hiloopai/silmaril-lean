module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeModel

/-! # Chosen-model construction for a joined seed extension -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented

open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.ValueCoproducts (valueSumCofan valueSumIsColimit)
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

set_option hygiene false in
local notation "Val" => ValueCategory p
set_option hygiene false in
local notation "inc" => inclusion p

/-- Uniformity holds for every state map in the chosen value category and
every commuting square of computation steps. -/
theorem uniformity {A D : Val} {B : Q}
    (f : A.obj ⟶ B ⨿ A.obj) (g : D.obj ⟶ B ⨿ D.obj) (h : A ⟶ D)
    (square : f ≫ coprod.map (𝟙 B) h.hom = h.hom ≫ g) :
    iterateChosen S f = h.hom ≫ iterateChosen S g :=
  ChosenInstructionFreeModel.uniformity p f g h square

section Freyd

attribute [local instance] valueCartesian valueBraided valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨p.includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

set_option hygiene false in
local notation "Distrib" => DistributorReturns p
local infixr:70 " ×ₜ " => Silmaril.product
local infixr:65 " ⊕ₜ " => Silmaril.coprod

open CfgEta.TypeCategory (returnRegion)
open CfgEta.TypeCategory.Retained (distributorRegion)
open Paper.WithCaseReturns (distributorTerm)
open Paper.RetainedLet (unpackBody)

/-- An equation relating the typed distributor term to the literal guarded
distributor supplies the instruction-free return representative. -/
theorem distributorReturns_of_rewrite
    (rewrite : ∀ X A B : τ, S [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)]) : Distrib :=
  ChosenInstructionFreeModel.distributorReturns_of_rewrite p rewrite

/-- The joined case-return and branch-binding rules already handle the
selected arms. For this representative only moving the outer destructure
inside the term return is required. -/
theorem distributorReturn_rewrite_of_unpack {X A B : τ}
    (h : S [X ×ₜ (A ⊕ₜ B)]
      (unpackBody (returnRegion (.case (.var 0)
        (.inl (.pair (.var 2) (.var 0))) (.inr (.pair (.var 2) (.var 0))))))
      (returnRegion (distributorTerm : Tm Φ)) [(X ×ₜ A) ⊕ₜ (X ×ₜ B)]) :
    S [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)] :=
  ChosenInstructionFreeModel.distributorReturn_rewrite_of_unpack p h

theorem valueDistributive (d : Distrib) : DistributiveTensor Val :=
  ChosenInstructionFreeModel.valueDistributive p d

/-- The distributor representative completes the strong Elgot Freyd fields. -/
@[instance_reducible]
noncomputable def strongElgotOfDistributorReturns (d : Distrib) :
    letI := valueDistributive p d
    StrongElgotFreydCategory inc :=
  ChosenInstructionFreeModel.strongElgotOfDistributorReturns p d

theorem sharedTensor (d : Distrib) (X Y : Val) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    ∃ h : (inc).obj X ⊗ (inc).obj Y = (inc).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := (inc)) X Y = eqToIso h :=
  ChosenInstructionFreeModel.sharedTensor p d X Y

theorem centralUnit (d : Distrib) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    FreydCategory.CentralUnit inc :=
  ChosenInstructionFreeModel.centralUnit p d

end Freyd

section ExactValidity

open Semantics.Categorical

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] [HasEff Ψ ε]
variable (p₁ : Presentation (τ := T) (Φ := Ψ) pe)
variable {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}

set_option hygiene false in
local notation "D" => DistributorReturns p₁
set_option hygiene false in
local notation "inc₁" => inclusion p₁

attribute [local instance] valueCartesian valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta p₁.Eqv) :=
  ⟨p₁.includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot
attribute [local instance] valueBraided

/-- At the advertised object and hom universes, the existing `Valid`
quantifier applies to this chosen model once its distributor and exact
region-typing coherence are supplied. -/
theorem denote_eq_of_valid (d : D)
    (coherent :
      letI := valueDistributive p₁ d
      letI := strongElgotOfDistributorReturns p₁ d
      letI := instructions p₁
      RegionTypingCoherent (Φ := Ψ) inc₁ (typeModel p₁))
    (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Valid hr hs) :
    letI := valueDistributive p₁ d
    letI := strongElgotOfDistributorReturns p₁ d
    letI := instructions p₁
    denoteRegion inc₁ (typeModel p₁) hr = denoteRegion inc₁ (typeModel p₁) hs :=
  ChosenInstructionFreeModel.denote_eq_of_valid p₁ d coherent hr hs h

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented

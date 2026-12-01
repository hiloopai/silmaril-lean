module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeModel

/-! # Distributivity and uniformity of the chosen value inclusion -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values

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
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "S" => (Eqv (τ := τ) (Φ := Φ) pe)
local notation "Q" => Paper.Extension.Singleton.TypeCategory S
local notation "π" => Paper.Extension.Singleton.projection S

set_option hygiene false in
local notation "Val" => ValueCategory (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc" => inclusion (τ := τ) (Φ := Φ) pe

/-- Every chosen value map lifts to a state map covered by the native uniformity rule. -/
theorem stateRepresentative {A B : Q} {f : A ⟶ B} (hf : HomProperty pe f) :
    ∃ f₀ : A.as ⟶ B.as, InstructionFreeReturn f₀ ∧ (π).map f₀ = f :=
  ChosenInstructionFreeModel.stateRepresentative (Presentation.joined pe) hf

/-- Uniformity holds for every state map in the chosen value category and
every commuting square of computation steps. -/
theorem uniformity {A D : Val} {B : Q}
    (f : A.obj ⟶ B ⨿ A.obj) (g : D.obj ⟶ B ⨿ D.obj) (h : A ⟶ D)
    (square : f ≫ coprod.map (𝟙 B) h.hom = h.hom ≫ g) :
    iterateChosen S f = h.hom ≫ iterateChosen S g :=
  ChosenInstructionFreeModel.uniformity (Presentation.joined pe) f g h square

section Freyd

attribute [local instance] valueCartesian valueBraided valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨includesUnitEta pe⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

set_option hygiene false in
local notation "Distrib" => DistributorReturns (τ := τ) (Φ := Φ) pe
local infixr:70 " ×ₜ " => Silmaril.product
local infixr:65 " ⊕ₜ " => Silmaril.coprod

/-- The faithful value inclusion has the exact chosen tensor and unit. -/
@[instance_reducible]
noncomputable def freyd : FreydCategory inc :=
  ChosenInstructionFreeModel.freyd (Presentation.joined pe)

/-- The retained distributor already has the copying and discard certificates.
An instruction-free return representative supplies the remaining condition. -/
theorem distributorReturns_iff :
    Distrib ↔ ∀ X A B : τ,
      @ProjectedPureReturn τ _ Φ _ S Bool noInstructions false
        _ _ (((π).mapIso (Paper.RetainedCase.distributorIso X A B)).hom) :=
  ChosenInstructionFreeModel.distributorReturns_iff (Presentation.joined pe)

open CfgEta.TypeCategory (returnRegion)
open CfgEta.TypeCategory.Retained (distributorRegion)
open Paper.WithCaseReturns (distributorTerm)
open Paper.RetainedLet (unpackBody)

/-- An equation relating the typed distributor term to the literal guarded
distributor supplies the instruction-free return representative. -/
theorem distributorReturns_of_rewrite
    (rewrite : ∀ X A B : τ, S [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)]) : Distrib :=
  ChosenInstructionFreeModel.distributorReturns_of_rewrite (Presentation.joined pe) rewrite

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
  ChosenInstructionFreeModel.distributorReturn_rewrite_of_unpack (Presentation.joined pe) h

/-- Value-side distributivity is equivalent to admitting the inverse
retained-sum comparison as a chosen value map. -/
theorem valueDistributive_iff : DistributiveTensor Val ↔ Distrib :=
  ChosenInstructionFreeModel.valueDistributive_iff (Presentation.joined pe)

theorem valueDistributive (d : Distrib) : DistributiveTensor Val :=
  ChosenInstructionFreeModel.valueDistributive (Presentation.joined pe) d

/-- The distributor representative completes the strong Elgot Freyd fields. -/
@[instance_reducible]
noncomputable def strongElgotOfDistributorReturns (d : Distrib) :
    letI := valueDistributive pe d
    StrongElgotFreydCategory inc :=
  ChosenInstructionFreeModel.strongElgotOfDistributorReturns (Presentation.joined pe) d

theorem sharedTensor (d : Distrib) (X Y : Val) :
    letI := valueDistributive pe d
    letI := strongElgotOfDistributorReturns pe d
    ∃ h : (inc).obj X ⊗ (inc).obj Y = (inc).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := (inc)) X Y = eqToIso h :=
  ChosenInstructionFreeModel.sharedTensor (Presentation.joined pe) d X Y

theorem centralUnit (d : Distrib) :
    letI := valueDistributive pe d
    letI := strongElgotOfDistributorReturns pe d
    FreydCategory.CentralUnit inc :=
  ChosenInstructionFreeModel.centralUnit (Presentation.joined pe) d

end Freyd

section ExactValidity

open Semantics.Categorical

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] [HasEff Ψ ε]
variable {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}

set_option hygiene false in
local notation "D" => DistributorReturns (τ := T) (Φ := Ψ) pe
set_option hygiene false in
local notation "inc₁" => inclusion (τ := T) (Φ := Ψ) pe

attribute [local instance] valueCartesian valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta (Eqv (τ := T) (Φ := Ψ) pe)) :=
  ⟨includesUnitEta pe⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot
attribute [local instance] valueBraided

/-- At the advertised object and hom universes, the existing `Valid`
quantifier applies to this chosen model once its distributor and exact
region-typing coherence are supplied. -/
theorem denote_eq_of_valid (d : D)
    (coherent :
      letI := valueDistributive pe d
      letI := strongElgotOfDistributorReturns pe d
      letI := instructions (τ := T) (Φ := Ψ) pe
      RegionTypingCoherent (Φ := Ψ) inc₁ (typeModel pe))
    (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Valid hr hs) :
    letI := valueDistributive pe d
    letI := strongElgotOfDistributorReturns pe d
    letI := instructions (τ := T) (Φ := Ψ) pe
    denoteRegion inc₁ (typeModel pe) hr = denoteRegion inc₁ (typeModel pe) hs :=
  ChosenInstructionFreeModel.denote_eq_of_valid (Presentation.joined pe) d coherent hr hs h

/-- Once the chosen interpreter reads back to the packed arrows, validity
reflects to the native relation at every exact input and ordered exit. -/
theorem eqv_of_valid_of_packed_readback (d : D)
    (coherent :
      letI := valueDistributive pe d
      letI := strongElgotOfDistributorReturns pe d
      letI := instructions (τ := T) (Φ := Ψ) pe
      RegionTypingCoherent (Φ := Ψ) inc₁ (typeModel pe))
    (readback :
      letI := valueDistributive pe d
      letI := strongElgotOfDistributorReturns pe d
      letI := instructions (τ := T) (Φ := Ψ) pe
      ∀ {Γ : VCtx T} {L : LCtx T} {r : Region Ψ} (ht : HasType Γ r L),
        pack pe ht =
          (inc₁).map (inputRecordIso (typeModel pe) Γ).inv ≫ denoteRegion inc₁ (typeModel pe) ht ≫
            (inc₁).map (packLabel (typeModel pe) L))
    (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Valid hr hs) :
    Eqv pe Γ r s L := by
  apply (pack_eq_iff pe hr hs).mp
  exact (readback hr).trans ((congrArg (fun f => _ ≫ f ≫ _) (denote_eq_of_valid pe d coherent hr hs h)).trans
    (readback hs).symm)

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values

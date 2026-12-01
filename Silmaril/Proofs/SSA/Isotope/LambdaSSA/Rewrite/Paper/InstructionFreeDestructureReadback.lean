module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenGeneratedReadback

/-! # Generated readback for the instruction-free destructure model over free codes -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking (Valid)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
  (presentation valueDistributive strongElgot centralUnit sharedTensor distributorReturns
    destructureSeedDenotes valid_of_eqv denote_eq_of_valid)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.Generation (Generated)
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w m n x y

section Model

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)
  {V : Type m} {C : Type n} [Category.{x} V] [Category.{y} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

include shared in
theorem eqvDenotes : SeedDenotes (Seed := WithInstructionFreeDestructure.Eqv (τ := τ) (Φ := Φ) pe) J M := by
  intro Γ r s L h hr hs
  refine ⟨_, denoteRegion_spec J M hr, ?_⟩
  rw [Paper.Extension.Singleton.Uniformity.sound J M shared
    (fun h => h.elim (Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.seedDenotes pe J M shared) (destructureSeedDenotes J M shared))
    (Paper.Extension.Singleton.Uniformity.instructionFree_value J M shared) h hr hs]
  exact denoteRegion_spec J M hs

end Model

section FreeCodes

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := Ty κ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc" => Values.Presented.inclusion (P)
set_option hygiene false in
local notation "M" => Values.Presented.typeModel (P)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Φ) pe)) :=
  ⟨(P).includesUnitEta⟩
attribute [local instance] Paper.Extension.Singleton.StructuralValues.computationPremonoidal
  Paper.Extension.Singleton.StructuralValues.computationSymmetric
  Paper.Extension.Singleton.StructuralValues.computationDistributive guardedIteration guardedElgot

variable {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Φ}

set_option backward.isDefEq.respectTransparency false in
theorem coherent :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    RegionTypingCoherent (Φ := Φ) (inc) (M) := by
  let := valueDistributive (τ := Ty κ) (Φ := Φ) pe
  let := strongElgot (τ := Ty κ) (Φ := Φ) pe
  let := Values.Presented.instructions (P)
  exact RegionTypingCoherent.freeCodes _ _

set_option backward.isDefEq.respectTransparency false in
theorem sound :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    haveI := centralUnit (τ := Ty κ) (Φ := Φ) pe
    haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent pe
    SeedDenotes (Seed := WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Φ) pe) (inc) (M) := by
  let := valueDistributive (τ := Ty κ) (Φ := Φ) pe
  let := strongElgot (τ := Ty κ) (Φ := Φ) pe
  let := Values.Presented.instructions (P)
  have := centralUnit (τ := Ty κ) (Φ := Φ) pe
  have : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent pe
  intro _ _ _ _ h hr hs
  exact eqvDenotes (τ := Ty κ) (Φ := Φ) pe (inc) (M) (sharedTensor pe) h hr hs

set_option backward.isDefEq.respectTransparency false in
theorem denoteFunctor_map_generated {A B : Ty κ}
    {f : Paper.Extension.Singleton.ofType (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Φ) pe) A ⟶
      Paper.Extension.Singleton.ofType (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Φ) pe) B}
    (hf : Generated (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Φ) pe) f) :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    haveI := centralUnit (τ := Ty κ) (Φ := Φ) pe
    haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent pe
    (denoteFunctor (inc) (M) (sharedTensor pe) (sound pe)).map f = f :=
  ChosenGeneratedReadback.denoteFunctor_map_generated (P) (distributorReturns pe) (coherent pe) (sound pe) hf

set_option backward.isDefEq.respectTransparency false in
theorem readback_of_generated (hr : HasType Γ r L) (g : Generated (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Φ) pe) (WithInstructionFreeDestructure.pack pe hr)) :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    WithInstructionFreeDestructure.pack pe hr =
      (inc).map (inputRecordIso (M) Γ).inv ≫ denoteRegion (inc) (M) hr ≫ (inc).map (packLabel (M) L) :=
  ChosenGeneratedReadback.readback_of_generated (P) (distributorReturns pe) (coherent pe) (sound pe) hr g

end FreeCodes

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

set_option backward.isDefEq.respectTransparency false in
theorem eqv_iff_valid_of_generated (hr : HasType Γ r L) (hs : HasType Γ s L)
    (gr : Generated (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Ψ) pe) (WithInstructionFreeDestructure.pack pe hr))
    (gs : Generated (WithInstructionFreeDestructure.Eqv (τ := Ty κ) (Φ := Ψ) pe) (WithInstructionFreeDestructure.pack pe hs)) :
    WithInstructionFreeDestructure.Eqv pe Γ r s L ↔ Valid hr hs := by
  refine ⟨fun h => valid_of_eqv pe h hr hs, fun h => (WithInstructionFreeDestructure.pack_eq_iff pe hr hs).mp ?_⟩
  rw [readback_of_generated pe hr gr, readback_of_generated pe hs gs,
    denote_eq_of_valid pe (coherent pe) hr hs h]

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback

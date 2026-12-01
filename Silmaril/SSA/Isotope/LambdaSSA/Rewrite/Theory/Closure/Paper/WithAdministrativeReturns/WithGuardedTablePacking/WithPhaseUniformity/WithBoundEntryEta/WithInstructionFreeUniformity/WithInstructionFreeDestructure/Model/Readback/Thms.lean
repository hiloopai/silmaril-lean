module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback

/-! # Packed readback in the chosen instruction-free destructure model

The chosen model interprets its own quotient by `denoteFunctor`. Both that
functor and the identity preserve the chosen coordinates and agree on
primitives, so they agree on every generated arrow. Over free type codes,
typing coherence holds, so generated packed arrows read back to native
denotation. The remaining premise, `Task.packedGeneration`, is syntactic.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.Generation (Generated)
open Semantics.Categorical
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
/-- Every equation of the opt-in closure has one denotation at both typed
endpoints, in every coherent shared-tensor model at any universes. -/
theorem eqvDenotes : SeedDenotes (Seed := Eqv (τ := τ) (Φ := Φ) pe) J M :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback.eqvDenotes pe J M shared

end Model

section FreeCodes

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {ε : Type w} [HasEff Φ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r : Region Φ}

set_option hygiene false in
local notation "P" => presentation (τ := Ty κ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc" => Values.Presented.inclusion (P)
set_option hygiene false in
local notation "M" => Values.Presented.typeModel (P)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta (Eqv (τ := Ty κ) (Φ := Φ) pe)) :=
  ⟨(P).includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

/-- `RegionTypingCoherent.freeCodes` for the chosen model. -/
theorem regionTypingCoherent :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    RegionTypingCoherent (Φ := Φ) (inc) (M) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback.coherent pe

/-- The chosen model is sound for its own quotient. -/
theorem chosenSeedDenotes :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    haveI := centralUnit (τ := Ty κ) (Φ := Φ) pe
    haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := regionTypingCoherent pe
    SeedDenotes (Seed := Eqv (τ := Ty κ) (Φ := Φ) pe) (inc) (M) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback.sound pe

/-- The chosen model's interpretation of its own quotient fixes every
generated arrow. -/
theorem denoteFunctor_map_generated {A B : Ty κ}
    {f : ofType (Eqv (τ := Ty κ) (Φ := Φ) pe) A ⟶ ofType (Eqv (τ := Ty κ) (Φ := Φ) pe) B}
    (hf : Generated (Eqv (τ := Ty κ) (Φ := Φ) pe) f) :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    haveI := centralUnit (τ := Ty κ) (Φ := Φ) pe
    haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := regionTypingCoherent pe
    (Paper.Extension.Singleton.denoteFunctor (inc) (M) (sharedTensor pe) (chosenSeedDenotes pe)).map f = f :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback.denoteFunctor_map_generated pe hf

/-- A generated packed arrow equals the chosen model's native denotation,
through the chosen input product and ordered exit coproduct isomorphisms. -/
theorem readback_of_generated (hr : HasType Γ r L)
    (g : Generated (Eqv (τ := Ty κ) (Φ := Φ) pe) (pack pe hr)) :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    pack pe hr =
      (inc).map (inputRecordIso (M) Γ).inv ≫ denoteRegion (inc) (M) hr ≫ (inc).map (packLabel (M) L) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback.readback_of_generated pe hr g

/-- Under the open syntactic premise, readback holds at every exactly typed
region. -/
theorem readback (gen : Task.packedGeneration (τ := Ty κ) (Φ := Φ) pe) (hr : HasType Γ r L) :
    letI := valueDistributive (τ := Ty κ) (Φ := Φ) pe
    letI := strongElgot (τ := Ty κ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    pack pe hr =
      (inc).map (inputRecordIso (M) Γ).inv ≫ denoteRegion (inc) (M) hr ≫ (inc).map (packLabel (M) L) :=
  readback_of_generated pe hr (gen hr)

end FreeCodes

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

/-- At the advertised universes, the repaired native relation coincides with
the unchanged `Valid` at endpoints whose packed arrows are generated. -/
theorem eqv_iff_valid_of_generated (hr : HasType Γ r L) (hs : HasType Γ s L)
    (gr : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hr))
    (gs : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hs)) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureReadback.eqv_iff_valid_of_generated
    pe hr hs gr gs

/-- Completeness for every exactly typed pair, conditional on the open
syntactic premise. -/
theorem eqv_iff_valid (gen : Task.packedGeneration (τ := Ty κ) (Φ := Ψ) pe)
    (hr : HasType Γ r L) (hs : HasType Γ s L) : Eqv pe Γ r s L ↔ Valid hr hs :=
  eqv_iff_valid_of_generated pe hr hs (gen hr) (gen hs)

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

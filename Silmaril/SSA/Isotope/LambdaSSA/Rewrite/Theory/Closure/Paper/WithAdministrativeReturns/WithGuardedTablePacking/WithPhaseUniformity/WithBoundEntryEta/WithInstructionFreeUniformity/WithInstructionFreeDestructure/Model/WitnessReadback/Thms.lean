module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.WitnessReadback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureWitnessReadback

/-! # Coherence and completeness from per-witness readback

The packed arrow of an exactly typed region depends only on the region and
its interface. Per-witness readback therefore makes the chosen model
region-typing coherent at every type algebra. At the advertised universes it
gives the iff between the opt-in `Eqv` and the unchanged `Valid`, with the
original quantifier, input contexts and ordered exits. Neither statement
assumes free codes or packed generation.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Semantics.Categorical

universe u v w

section Coherence

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc" => Values.Presented.inclusion (P)
set_option hygiene false in
local notation "M" => Values.Presented.typeModel (P)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta (Eqv (τ := τ) (Φ := Φ) pe)) :=
  ⟨(P).includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

/-- Per-witness readback makes the chosen model region-typing coherent over
arbitrary type formers. -/
theorem regionTypingCoherent_of_witnessReadback (h : Task.witnessReadback (τ := τ) (Φ := Φ) pe) :
    letI := valueDistributive (τ := τ) (Φ := Φ) pe
    letI := strongElgot (τ := τ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    RegionTypingCoherent (Φ := Φ) (inc) (M) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureWitnessReadback.regionTypingCoherent pe h

end Coherence

section FreeCodes

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- Over free codes, the new premise follows from the existing open premise. -/
theorem witnessReadback_of_packedGeneration (gen : Task.packedGeneration (τ := Ty κ) (Φ := Φ) pe) :
    Task.witnessReadback (τ := Ty κ) (Φ := Φ) pe :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureWitnessReadback.of_packedGeneration pe gen

end FreeCodes

section ExactValidity

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Δ : VCtx T} {K : LCtx T} {p q : Region Ψ}

/-- Completeness over arbitrary type formers at the advertised universes,
conditional on per-witness readback of the chosen model. -/
theorem eqv_iff_valid_of_witnessReadback (h : Task.witnessReadback (τ := T) (Φ := Ψ) pe)
    (hp : HasType Δ p K) (hq : HasType Δ q K) : Eqv pe Δ p q K ↔ Valid hp hq :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureWitnessReadback.eqv_iff_valid pe h hp hq

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.WitnessReadback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Thms

/-! # Coherence and completeness from per-witness readback -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureWitnessReadback

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking (Valid)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  hiding Eqv pack_eq_iff
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
  (presentation valueDistributive strongElgot valid_of_eqv denote_eq_of_valid pack pack_eq_iff Eqv
    Task.witnessReadback Task.packedGeneration readback)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical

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

theorem regionTypingCoherent (h : Task.witnessReadback (τ := τ) (Φ := Φ) pe) :
    letI := valueDistributive (τ := τ) (Φ := Φ) pe
    letI := strongElgot (τ := τ) (Φ := Φ) pe
    letI := Values.Presented.instructions (P)
    RegionTypingCoherent (Φ := Φ) (inc) (M) := by
  let := valueDistributive (τ := τ) (Φ := Φ) pe
  let := strongElgot (τ := τ) (Φ := Φ) pe
  let := Values.Presented.instructions (P)
  refine ⟨fun {Γ _ L hr _ _} df dg => ?_⟩
  have e := (h hr df).symm.trans (h hr dg)
  have : IsIso (packLabel (M) L) := (packLabelIso (M) L).isIso_hom
  exact (cancel_mono _).1 ((cancel_epi _).1 e)

end Coherence

section FreeCodes

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {ε : Type w} [HasEff Φ ε] (pe : ε)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta (Eqv (τ := Ty κ) (Φ := Φ) pe)) :=
  ⟨(presentation (τ := Ty κ) (Φ := Φ) pe).includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

theorem of_packedGeneration (gen : Task.packedGeneration (τ := Ty κ) (Φ := Φ) pe) :
    Task.witnessReadback (τ := Ty κ) (Φ := Φ) pe := by
  let := valueDistributive (τ := Ty κ) (Φ := Φ) pe
  let := strongElgot (τ := Ty κ) (Φ := Φ) pe
  let := Values.Presented.instructions (presentation (τ := Ty κ) (Φ := Φ) pe)
  have := WithInstructionFreeDestructure.regionTypingCoherent (κ := κ) (Φ := Φ) pe
  intro _ _ _ hr _ df
  rw [df.eq_denote]
  exact readback pe gen hr

end FreeCodes

section ExactValidity

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Δ : VCtx T} {K : LCtx T} {p q : Region Ψ}

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta (Eqv (τ := T) (Φ := Ψ) pe)) :=
  ⟨(presentation (τ := T) (Φ := Ψ) pe).includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

theorem eqv_iff_valid (h : Task.witnessReadback (τ := T) (Φ := Ψ) pe)
    (hp : HasType Δ p K) (hq : HasType Δ q K) : Eqv pe Δ p q K ↔ Valid hp hq := by
  refine ⟨fun e => valid_of_eqv pe e hp hq, fun hv => (pack_eq_iff pe hp hq).mp ?_⟩
  let := valueDistributive (τ := T) (Φ := Ψ) pe
  let := strongElgot (τ := T) (Φ := Ψ) pe
  let := Values.Presented.instructions (presentation (τ := T) (Φ := Ψ) pe)
  rw [h hp (denoteRegion_spec _ _ hp), h hq (denoteRegion_spec _ _ hq),
    denote_eq_of_valid pe (regionTypingCoherent pe h) hp hq hv]

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructureWitnessReadback

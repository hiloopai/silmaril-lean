module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairBindClosure
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.ReturnFusion.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureClosure
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BinaryLetBind.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenGeneratedReadback
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairReturnGeneration
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms

/-! # Soundness, packing and chosen readback with binary-let return fusion -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (presentation Eqv pack Step)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton (SeedDenotes packedBoundArrow_eq_iff ofRegion)
open Paper.Extension.Singleton.Uniformity (Closed closed instructionFree_value InstructionFreeReturn)
open Paper.Extension.Singleton.Generation (Generated)
open Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w m n x y

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}

theorem of_let₂Return (h : Step Γ r s L) : Eqv pe Γ r s L :=
  closed.contextual (.extra h.typed.1 h.typed.2 (.inl (.inr h)))

/-- Every derivation of the case-to-bind closure is a derivation here. -/
theorem of_cases (h : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Eqv pe Γ r s L) : Eqv pe Γ r s L := by
  have c : Closed (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.presentation (τ := τ) (Φ := Φ) pe).seed
      InstructionFreeReturn (Eqv pe) :=
    ⟨fun e => closed.contextual (e.mapSeed fun h => h.imp_left Or.inl), closed.uniformity⟩
  exact h.le c

theorem of_caseBind (h : Paper.WithCaseBind.Step Γ r s L) : Eqv pe Γ r s L :=
  of_cases pe (PairCaseClosure.of_caseBind pe h)

theorem of_sum (h : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Γ r s L) : Eqv pe Γ r s L :=
  of_cases pe (PairCaseClosure.of_sum pe h)

theorem of_bind (h : BinaryLetBind.Step Γ r s L) : Eqv pe Γ r s L :=
  of_cases pe (PairCaseClosure.of_bind pe h)

theorem of_pairReturn (h : Paper.WithPairReturns.Step Γ r s L) : Eqv pe Γ r s L :=
  of_cases pe (PairCaseClosure.of_pairReturn pe h)

theorem pack_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L :=
  (packedBoundArrow_eq_iff (Eqv (Φ := Φ) pe) (fun h => by cases h with
    | reentry R he hb =>
      exact of_cases pe (PairCaseClosure.of_sums pe (PairSumClosure.of_binds pe (PairBindClosure.of_pairReturns pe (PairDestructureClosure.of_destructure pe (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.of_instructionFreeUniformity pe
        (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.of_joined pe ((Paper.WithBoundEntryEta.reentry R he hb).mapSeed Or.inr))))))))
    hr hs).trans (Paper.Extension.Singleton.Uniformity.eqv_iff hr hs)

section Model

variable {V : Type m} {C : Type n} [Category.{x} V] [Category.{y} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

/-- The new rule has one denotation at both endpoints. -/
theorem let₂Return_denotes : SeedDenotes (Seed := Step (τ := τ) (Φ := Φ)) J M := by
  intro Γ r s L h hr hs
  refine ⟨_, denoteRegion_spec J M hr, ?_⟩
  have e : denoteRegion J M hr = denoteRegion J M hs := by
    cases h with
    | fuse hi ha hb => exact (Semantics.Categorical.denote_let₂_boundReturn_fusion J M hi ha hb).symm
  rw [e]
  exact denoteRegion_spec J M hs

include shared in
/-- Every equation of the extension has one denotation in every model of the class. -/
theorem denote_eq (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) :
    denoteRegion J M hr = denoteRegion J M hs :=
  Paper.Extension.Singleton.Uniformity.sound J M shared
    (fun h => h.elim (fun caseOld => caseOld.elim (fun sumOld => sumOld.elim (fun bindOld => bindOld.elim (fun pairOld => pairOld.elim
      (fun old => old.elim (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.seedDenotes pe J M shared)
        (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.destructureSeedDenotes J M shared))
      (PairReturnGeneration.step_denotes J M))
      (fun bind _ _ => bind.denotes J M)) (PairSumClosure.sum_denotes J M))
      (Paper.WithCaseBind.step_denotes J M)) (let₂Return_denotes J M))
    (instructionFree_value J M shared) h hr hs

include shared in
theorem eqvDenotes : SeedDenotes (Seed := Eqv (τ := τ) (Φ := Φ) pe) J M := by
  intro Γ r s L h hr hs
  refine ⟨_, denoteRegion_spec J M hr, ?_⟩
  rw [denote_eq pe J M shared h hr hs]
  exact denoteRegion_spec J M hs

end Model

/-- The extension is sound for the unchanged validity quantifier. -/
theorem valid_of_eqv (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) :
    Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  fun J _ _ M _ _ shared => denote_eq pe J M shared h hr hs

/-- The checked destructure derivation of the distributor transports. -/
theorem distributorReturns : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.DistributorReturns (presentation (τ := τ) (Φ := Φ) pe) :=
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.distributorReturns_of_rewrite _
    (fun X A B => of_cases pe (PairCaseClosure.of_sums pe (PairSumClosure.of_binds pe (PairBindClosure.of_pairReturns pe (PairDestructureClosure.of_destructure pe (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.distributor_return pe X A B))))))

section FreeCodes

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {ε : Type w} [HasEff Φ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r : Region Φ}

set_option hygiene false in
local notation "P" => presentation (τ := Ty κ) (Φ := Φ) pe
set_option hygiene false in
local notation "d" => distributorReturns (τ := Ty κ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.inclusion (P)
set_option hygiene false in
local notation "M" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.typeModel (P)

attribute [local instance] Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueCartesian Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueHasFiniteCoproducts
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueBraided
local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta (Eqv (τ := Ty κ) (Φ := Φ) pe)) :=
  ⟨(P).includesUnitEta⟩
attribute [local instance] Paper.Extension.Singleton.StructuralValues.computationPremonoidal
  Paper.Extension.Singleton.StructuralValues.computationSymmetric
  Paper.Extension.Singleton.StructuralValues.computationDistributive
  Paper.Extension.Singleton.guardedIteration Paper.Extension.Singleton.guardedElgot

set_option backward.isDefEq.respectTransparency false in
theorem coherent :
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueDistributive (P) (d)
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.strongElgotOfDistributorReturns (P) (d)
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.instructions (P)
    RegionTypingCoherent (Φ := Φ) (inc) (M) := by
  let := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueDistributive (P) (d)
  let := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.strongElgotOfDistributorReturns (P) (d)
  let := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.instructions (P)
  exact RegionTypingCoherent.freeCodes _ _

set_option backward.isDefEq.respectTransparency false in
theorem sound :
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueDistributive (P) (d)
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.strongElgotOfDistributorReturns (P) (d)
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.instructions (P)
    haveI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.centralUnit (P) (d)
    haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent pe
    SeedDenotes (Seed := Eqv (τ := Ty κ) (Φ := Φ) pe) (inc) (M) := by
  let := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueDistributive (P) (d)
  let := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.strongElgotOfDistributorReturns (P) (d)
  let := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.instructions (P)
  have := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.centralUnit (P) (d)
  have : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent pe
  intro _ _ _ _ h hr hs
  exact eqvDenotes (τ := Ty κ) (Φ := Φ) pe (inc) (M) (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.sharedTensor (P) (d)) h hr hs

set_option backward.isDefEq.respectTransparency false in
theorem readback_of_generated (hr : HasType Γ r L)
    (g : Generated (Eqv (τ := Ty κ) (Φ := Φ) pe) (pack pe hr)) :
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.valueDistributive (P) (d)
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.strongElgotOfDistributorReturns (P) (d)
    letI := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.instructions (P)
    pack pe hr =
      (inc).map (inputRecordIso (M) Γ).inv ≫ denoteRegion (inc) (M) hr ≫ (inc).map (packLabel (M) L) :=
  ChosenGeneratedReadback.readback_of_generated (P) (d) (coherent pe) (sound pe) hr g

end FreeCodes

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

set_option backward.isDefEq.respectTransparency false in
theorem eqv_iff_valid_of_generated (hr : HasType Γ r L) (hs : HasType Γ s L)
    (gr : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hr))
    (gs : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hs)) :
    Eqv pe Γ r s L ↔ Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs := by
  refine ⟨fun h => valid_of_eqv pe h hr hs, fun h => (pack_eq_iff pe hr hs).mp ?_⟩
  rw [readback_of_generated pe hr gr, readback_of_generated pe hs gs,
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.denote_eq_of_valid _ (distributorReturns pe) (coherent pe) hr hs h]

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Region.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure

/-! # Packed generation of CFG-free regions over capture-sum terms -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind (presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing (CaptureSumTerm)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind (CaseRegion)
open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)
open PackedLetComposition

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

section Generic

variable {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

set_option hygiene false in
local notation "S" => p.Eqv

include includePair includeSum includeBind includeCaseBind in
/-- Every CFG-free region over capture-sum terms, at any capture and ordered
exit list, has a generated packed arrow. -/
theorem generated_pack_of {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (h : CaseRegion Γ r L) :
    Generated S (packedBoundArrow S h.typed) := by
  induction h with
  | br hℓ ht =>
    exact PackedCaseComposition.generated_pack_br p hℓ ht.typed
      (PackedSumGeneration.generated_pack_of p includePair includeSum ht)
  | let₁ ha hr ih =>
    exact generated_pack_let p ha.typed hr.typed (PackedSumGeneration.generated_pack_of p includePair includeSum ha) ih
  | let₂ ha hr ih =>
    exact PackedLet2Composition.generated_pack_let₂ p includeBind ha.typed hr.typed
      (PackedSumGeneration.generated_pack_of p includePair includeSum ha) ih
  | case ha hl hr ihl ihr =>
    exact PackedCaseComposition.generated_pack_case p includeCaseBind ha.typed hl.typed hr.typed
      (PackedSumGeneration.generated_pack_of p includePair includeSum ha) ihl ihr

end Generic

theorem generated_pack (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (h : CaseRegion Γ r L) :
    Generated (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Eqv (τ := τ) (Φ := Φ) pe) (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.pack pe h.typed) :=
  generated_pack_of (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.presentation pe) (PairCaseClosure.of_pairReturn pe) (PairCaseClosure.of_sum pe)
    (PairCaseClosure.of_bind pe) (PairCaseClosure.of_caseBind pe) h

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseGeneration

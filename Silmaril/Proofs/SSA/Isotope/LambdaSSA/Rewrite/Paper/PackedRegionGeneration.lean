module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition

/-! # Packed generation of every exactly typed region -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

section Generic

variable {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)
  (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K →
      p.Eqv Δ r s K)

include includeCaseBind includeLet₂Return includeBind includePair includeSum in
/-- By induction on the region derivation: terms by term generation, branches,
unary and binary let and case by packed composition, and local CFGs of any
arity, nested or not, by the CFG step from the entry and every row. -/
theorem generated_pack_of {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    Generated p.Eqv (packedBoundArrow p.Eqv hr) := by
  have term : ∀ {Δ : VCtx τ} {a : Tm Φ} {A : τ} (ha : Tm.HasType Δ a A),
      Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha)) := fun ha =>
    PackedTermGeneration.generated_pack_of p includeCaseBind includeLet₂Return includeBind includePair includeSum ha
  induction hr with
  | br hℓ ha => exact PackedCaseComposition.generated_pack_br p hℓ ha (term ha)
  | case ha hl hr ihl ihr => exact PackedCaseComposition.generated_pack_case p includeCaseBind ha hl hr (term ha) ihl ihr
  | let₁ ha hr ih => exact PackedLetComposition.generated_pack_let p ha hr (term ha) ih
  | let₂ ha hr ih => exact PackedLet2Composition.generated_pack_let₂ p includeBind ha hr (term ha) ih
  | cfg R he hb ihe ihb => exact PackedCfgComposition.generated_pack_cfg p R he hb ihe ihb

end Generic

/-- Every exactly typed region of the binary-let-return closure has a generated packed arrow. -/
theorem generated_pack (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    Generated (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv (τ := τ) (Φ := Φ) pe) (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack pe hr) :=
  generated_pack_of (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation pe) (PairTermClosure.of_caseBind pe) (PairTermClosure.of_let₂Return pe)
    (PairTermClosure.of_bind pe) (PairTermClosure.of_pairReturn pe) (PairTermClosure.of_sum pe) hr

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionGeneration

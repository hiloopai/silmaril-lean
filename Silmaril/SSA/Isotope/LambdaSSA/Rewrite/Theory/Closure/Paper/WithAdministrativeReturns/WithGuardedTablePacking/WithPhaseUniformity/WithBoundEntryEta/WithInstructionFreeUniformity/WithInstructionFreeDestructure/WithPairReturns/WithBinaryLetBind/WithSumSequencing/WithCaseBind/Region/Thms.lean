module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Region.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseGeneration

/-! # Generated packed arrows of CFG-free regions over capture-sum terms

Every region former except the local CFG closes: branches to any exit of an
ordered exit list, unary let, binary let and case, with capture-sum terms at
the current capture. A local `cfg`, unit, term-level `let₁`, `let₂` and
`case`, and calls on computed arguments are not covered.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

/-- Generation in every presentation containing the pair-return, sum-sequencing,
binary-let binding and case-to-bind rules. -/
theorem generated_pack_caseRegion_of {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)
    (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
    (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
    (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
    (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
      Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (h : CaseRegion Γ r L) :
    Generated p.Eqv (packedBoundArrow p.Eqv h.typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseGeneration.generated_pack_of p includePair includeSum
    includeBind includeCaseBind h

theorem generated_pack_caseRegion (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (h : CaseRegion Γ r L) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe h.typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseGeneration.generated_pack pe h

/-- Completeness for CFG-free regions over capture-sum terms, at any capture
and ordered exit list. -/
theorem eqv_iff_valid_of_caseRegion (pe : ε) {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ} (hr : CaseRegion Γ r L) (hs : CaseRegion Γ s L) :
    Eqv pe Γ r s L ↔ Valid hr.typed hs.typed :=
  eqv_iff_valid_of_generated pe _ _ (generated_pack_caseRegion pe hr) (generated_pack_caseRegion pe hs)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

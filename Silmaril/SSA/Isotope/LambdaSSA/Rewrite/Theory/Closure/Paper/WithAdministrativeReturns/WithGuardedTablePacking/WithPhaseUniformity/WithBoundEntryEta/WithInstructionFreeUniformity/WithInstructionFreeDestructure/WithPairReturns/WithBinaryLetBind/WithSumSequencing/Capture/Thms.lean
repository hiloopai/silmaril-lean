module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Capture.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration

/-! # Generated returns of sum and empty-elimination trees at arbitrary captures -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

/-- Generation in every presentation containing the pair-return and
sum-sequencing rules. -/
theorem generated_pack_captureSum_of {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)
    (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
    (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureSumTerm Γ t A) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration.generated_pack_of p includePair includeSum h

theorem generated_pack_captureSum (pe : ε) {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureSumTerm Γ t A) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration.generated_pack pe h

/-- Completeness for returned sum and empty-elimination trees at an arbitrary capture. -/
theorem eqv_iff_valid_of_captureSum (pe : ε) {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {Γ : VCtx (Ty κ)} {t t' : Tm Ψ} {A : Ty κ} (h : CaptureSumTerm Γ t A) (h' : CaptureSumTerm Γ t' A) :
    Eqv pe Γ (.br 0 t) (.br 0 t') [A] ↔
      Valid (HasType.br (L := [A]) (ℓ := 0) rfl h.typed) (HasType.br (L := [A]) (ℓ := 0) rfl h'.typed) :=
  eqv_iff_valid_of_generated pe _ _ (Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration.generated_pack pe h) (Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration.generated_pack pe h')

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

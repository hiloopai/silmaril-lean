module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Capture.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration

/-! # Generated returns of pair trees of calls at arbitrary captures

Each pair is sequenced by the opt-in pair-return rule. Packed let composition
carries the sequenced binders, and weakening carries the weakened right
operand. The leaves are head returns, and the final pair of the two newest
captures is right whiskering of the second projection.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- The packed return of every pair tree of calls on captured variables is
generated, at an arbitrary capture. -/
theorem generated_pack_capture {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureCallTerm Γ t A) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration.generated_pack pe h

/-- The same generation in every presentation that contains the pair-return rule. -/
theorem generated_pack_capture_of {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)
    (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureCallTerm Γ t A) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration.generated_pack_of p includePair h

/-- Completeness for returned pair trees of calls at an arbitrary capture. -/
theorem eqv_iff_valid_of_captureCall {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {Γ : VCtx (Ty κ)} {t t' : Tm Ψ} {A : Ty κ} (h : CaptureCallTerm Γ t A) (h' : CaptureCallTerm Γ t' A) :
    Eqv pe Γ (.br 0 t) (.br 0 t') [A] ↔
      Valid (HasType.br (L := [A]) (ℓ := 0) rfl h.typed) (HasType.br (L := [A]) (ℓ := 0) rfl h'.typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration.eqv_iff_valid pe h h'

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

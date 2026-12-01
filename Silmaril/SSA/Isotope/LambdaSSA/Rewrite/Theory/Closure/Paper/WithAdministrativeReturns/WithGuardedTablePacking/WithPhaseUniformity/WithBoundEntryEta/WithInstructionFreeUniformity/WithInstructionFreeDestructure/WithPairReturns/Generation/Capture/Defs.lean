module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Defs

/-! # Left-to-right pair trees of calls at an arbitrary capture -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Terms at an arbitrary capture `Γ` built from captured variables and
primitive calls on captured variables by pairs, evaluated left to right. -/
inductive CaptureCallTerm (Γ : VCtx τ) : Tm Φ → τ → Prop where
  | var {i : Nat} {A : τ} (h : At Γ i A) : CaptureCallTerm Γ (.var i) A
  | call (p : Φ) {i : Nat} (h : At Γ i (instrSrc p)) : CaptureCallTerm Γ (.op p (.var i)) (instrTrg p)
  | pair {a b : Tm Φ} {A B : τ} :
      CaptureCallTerm Γ a A → CaptureCallTerm Γ b B → CaptureCallTerm Γ (.pair a b) (Silmaril.product A B)

theorem CaptureCallTerm.typed {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureCallTerm Γ t A) :
    Tm.HasType Γ t A := by
  induction h with
  | var h => exact .var h
  | call p h => exact .op (.var h)
  | pair _ _ ha hb => exact .pair ha hb

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

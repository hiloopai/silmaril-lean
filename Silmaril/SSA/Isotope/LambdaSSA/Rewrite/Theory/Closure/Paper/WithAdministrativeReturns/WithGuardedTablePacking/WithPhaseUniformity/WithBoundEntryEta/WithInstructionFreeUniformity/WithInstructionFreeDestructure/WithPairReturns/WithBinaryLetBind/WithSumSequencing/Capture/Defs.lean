module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Defs

/-! # Pair, injection and empty-elimination trees of calls at arbitrary captures -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Terms at an arbitrary capture built from captured variables and calls on
captured variables by left-to-right pairs, computed injections and empty
elimination. -/
inductive CaptureSumTerm (Γ : VCtx τ) : Tm Φ → τ → Prop where
  | var {i : Nat} {A : τ} (h : At Γ i A) : CaptureSumTerm Γ (.var i) A
  | call (p : Φ) {i : Nat} (h : At Γ i (instrSrc p)) : CaptureSumTerm Γ (.op p (.var i)) (instrTrg p)
  | pair {a b : Tm Φ} {A B : τ} :
      CaptureSumTerm Γ a A → CaptureSumTerm Γ b B → CaptureSumTerm Γ (.pair a b) (Silmaril.product A B)
  | inl {a : Tm Φ} {A : τ} (B : τ) : CaptureSumTerm Γ a A → CaptureSumTerm Γ (.inl a) (Silmaril.coprod A B)
  | inr {b : Tm Φ} (A : τ) {B : τ} : CaptureSumTerm Γ b B → CaptureSumTerm Γ (.inr b) (Silmaril.coprod A B)
  | abort {a : Tm Φ} (D : τ) : CaptureSumTerm Γ a Silmaril.empty → CaptureSumTerm Γ (.abort a) D

theorem CaptureSumTerm.typed {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureSumTerm Γ t A) :
    Tm.HasType Γ t A := by
  induction h with
  | var h => exact .var h
  | call p h => exact .op (.var h)
  | pair _ _ ha hb => exact .pair ha hb
  | inl _ _ ha => exact .inl ha
  | inr _ _ hb => exact .inr hb
  | abort _ _ ha => exact .abort ha

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

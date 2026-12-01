module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Capture.Defs

/-! # CFG-free regions over capture-sum terms

Regions built from branches to any exit of an ordered exit list, unary let,
binary let and case, whose terms are the capture-sum terms of
`CaptureSumTerm` at the current capture. Local CFGs are excluded.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

inductive CaseRegion : VCtx τ → Region Φ → LCtx τ → Prop where
  | br {Γ : VCtx τ} {L : LCtx τ} {ℓ : Nat} {A : τ} {t : Tm Φ} (hℓ : At L ℓ A) (ht : CaptureSumTerm Γ t A) :
      CaseRegion Γ (.br ℓ t) L
  | let₁ {Γ : VCtx τ} {L : LCtx τ} {A : τ} {a : Tm Φ} {r : Region Φ} (ha : CaptureSumTerm Γ a A) :
      CaseRegion (A :: Γ) r L → CaseRegion Γ (.let₁ a r) L
  | let₂ {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {a : Tm Φ} {r : Region Φ}
      (ha : CaptureSumTerm Γ a (Silmaril.product A B)) :
      CaseRegion (B :: A :: Γ) r L → CaseRegion Γ (.let₂ a r) L
  | case {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {a : Tm Φ} {l r : Region Φ}
      (ha : CaptureSumTerm Γ a (Silmaril.coprod A B)) :
      CaseRegion (A :: Γ) l L → CaseRegion (B :: Γ) r L → CaseRegion Γ (.case a l r) L

theorem CaseRegion.typed {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (h : CaseRegion Γ r L) : HasType Γ r L := by
  induction h with
  | br hℓ ht => exact .br hℓ ht.typed
  | let₁ ha _ ih => exact .let₁ ha.typed ih
  | let₂ ha _ ih => exact .let₂ ha.typed ih
  | case ha _ _ ihl ihr => exact .case ha.typed ihl ihr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

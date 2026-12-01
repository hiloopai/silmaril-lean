module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Defs

/-! # Opt-in return fusion for term-level binary let

The base closure already derives the returns of term-level `let₁`, of a
call on a computed operand, and of term-level `case`
(`WithAdministrativeReturns.let₁_let₁`, `let₁_op` and `let₁_case`). No
inherited rule moves a term-level `let₂` out of a return. The only new
seed, at an arbitrary exit of an arbitrary ordered exit list, is

`let₁ (let₂ a b) (br i 0) ≈ let₂ a (let₁ b (br i 0))`.

It evaluates `a` once and then `b` once. It is the equation
`denote_let₂_boundReturn_fusion`, which holds in every model.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

open Paper.Extension.Singleton (ofType packedBoundArrow)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

inductive Step : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop where
  | fuse {Γ : VCtx τ} {L : LCtx τ} {i : Nat} {A B D : τ} {a b : Tm Φ}
      (hi : At L i D) (ha : Tm.HasType Γ a (Silmaril.product A B)) (hb : Tm.HasType (B :: A :: Γ) b D) :
      Step Γ (.let₁ (.let₂ a b) (.br i (.var 0))) (.let₂ a (.let₁ b (.br i (.var 0)))) L

theorem Step.typed {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ} (h : Step Γ r s L) :
    HasType Γ r L ∧ HasType Γ s L := by
  cases h with
  | fuse hi ha hb => exact ⟨.let₁ (.let₂ ha hb) (.br hi (.var (i := 0) rfl)), .let₂ ha (.let₁ hb (.br hi (.var (i := 0) rfl)))⟩

variable {ε : Type w} [HasEff Φ ε] (pe : ε)

def presentation : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe :=
  ⟨fun Γ r s L => (WithCaseBind.presentation pe).seed Γ r s L ∨ Step Γ r s L,
    fun h => Or.inl ((WithCaseBind.presentation pe).includesJoined h)⟩

abbrev Eqv := (presentation (τ := τ) (Φ := Φ) pe).Eqv

abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶ ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

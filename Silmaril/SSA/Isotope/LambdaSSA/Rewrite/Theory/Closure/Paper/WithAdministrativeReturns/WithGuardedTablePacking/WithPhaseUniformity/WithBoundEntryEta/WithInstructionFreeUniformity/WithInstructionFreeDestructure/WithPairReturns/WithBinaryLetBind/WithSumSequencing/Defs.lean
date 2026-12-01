module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Defs

/-! # Opt-in sequencing of computed injections and empty elimination

Each rule evaluates the operand once at an arbitrary exit of an arbitrary
ordered exit list. It then applies the injection or the empty elimination to
the bound value. These are exactly the equations of
`ReturnFusion.denote_inl_boundReturn_sequencing`,
`denote_inr_boundReturn_sequencing` and
`denote_abort_boundReturn_sequencing`, which hold in every model.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

open Paper.Extension.Singleton (ofType packedBoundArrow)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

inductive Step : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop where
  | inl {Γ : VCtx τ} {L : LCtx τ} {i : Nat} {A B : τ} {a : Tm Φ}
      (hi : At L i (Silmaril.coprod A B)) (ha : Tm.HasType Γ a A) :
      Step Γ (.let₁ (.inl a) (.br i (.var 0))) (.let₁ a (.br i (.inl (.var 0)))) L
  | inr {Γ : VCtx τ} {L : LCtx τ} {i : Nat} {A B : τ} {a : Tm Φ}
      (hi : At L i (Silmaril.coprod A B)) (ha : Tm.HasType Γ a B) :
      Step Γ (.let₁ (.inr a) (.br i (.var 0))) (.let₁ a (.br i (.inr (.var 0)))) L
  | abort {Γ : VCtx τ} {L : LCtx τ} {i : Nat} {D : τ} {a : Tm Φ}
      (hi : At L i D) (ha : Tm.HasType Γ a Silmaril.empty) :
      Step Γ (.let₁ (.abort a) (.br i (.var 0))) (.let₁ a (.let₁ (.abort (.var 0)) (.br i (.var 0)))) L

theorem Step.typed {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ} (h : Step Γ r s L) :
    HasType Γ r L ∧ HasType Γ s L := by
  cases h with
  | inl hi ha => exact ⟨.let₁ (.inl ha) (.br hi (.var (i := 0) rfl)), .let₁ ha (.br hi (.inl (.var (i := 0) rfl)))⟩
  | inr hi ha => exact ⟨.let₁ (.inr ha) (.br hi (.var (i := 0) rfl)), .let₁ ha (.br hi (.inr (.var (i := 0) rfl)))⟩
  | abort hi ha =>
    exact ⟨.let₁ (.abort ha) (.br hi (.var (i := 0) rfl)),
      .let₁ ha (.let₁ (.abort (.var (i := 0) rfl)) (.br hi (.var (i := 0) rfl)))⟩

variable {ε : Type w} [HasEff Φ ε] (pe : ε)

def presentation : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe :=
  ⟨fun Γ r s L => (WithBinaryLetBind.presentation pe).seed Γ r s L ∨ Step Γ r s L,
    fun h => Or.inl ((WithBinaryLetBind.presentation pe).includesJoined h)⟩

abbrev Eqv := (presentation (τ := τ) (Φ := Φ) pe).Eqv

abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶ ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.ReturnFusion.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure

/-! # Soundness, packing and chosen readback with binary-let return fusion

The new seed is the universal equation `denote_let₂_boundReturn_fusion`.
Together with the earlier seeds, the extension is sound for the unchanged
`Valid`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton (SeedDenotes)
open Paper.Extension.Singleton.Generation (Generated)
open Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w m n x y

section General

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}

theorem of_let₂Return (h : Step Γ r s L) : Eqv pe Γ r s L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.of_let₂Return pe h

theorem of_cases (h : WithCaseBind.Eqv pe Γ r s L) : Eqv pe Γ r s L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.of_cases pe h

theorem pack_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.pack_eq_iff pe hr hs

theorem valid_of_eqv (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.valid_of_eqv pe h hr hs

variable {V : Type m} {C : Type n} [Category.{x} V] [Category.{y} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

/-- The new rule has one denotation at both endpoints in every coherent model. -/
theorem let₂Return_denotes : SeedDenotes (Seed := Step (τ := τ) (Φ := Φ)) J M :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.let₂Return_denotes J M

include shared in
theorem eqvDenotes : SeedDenotes (Seed := Eqv (τ := τ) (Φ := Φ) pe) J M := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.eqvDenotes pe J M shared

end General

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

theorem eqv_iff_valid_of_generated (hr : HasType Γ r L) (hs : HasType Γ s L)
    (gr : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hr))
    (gs : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hs)) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.eqv_iff_valid_of_generated pe hr hs gr gs

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

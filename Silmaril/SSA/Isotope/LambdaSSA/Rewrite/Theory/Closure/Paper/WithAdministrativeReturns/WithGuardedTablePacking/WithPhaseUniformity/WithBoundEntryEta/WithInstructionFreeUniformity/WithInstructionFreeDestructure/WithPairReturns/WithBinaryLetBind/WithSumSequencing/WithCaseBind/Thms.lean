module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure

/-! # Soundness, packing and chosen readback with case-to-bind conversion

The new seed is `Paper.WithCaseBind.Step`, sound in every coherent model by
`Paper.WithCaseBind.step_denotes`. Together with the earlier seeds, the
extension is sound for the unchanged `Valid`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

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

theorem of_caseBind (h : Paper.WithCaseBind.Step Γ r s L) : Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure.of_caseBind pe h

theorem of_sums (h : WithSumSequencing.Eqv pe Γ r s L) : Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure.of_sums pe h

theorem pack_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure.pack_eq_iff pe hr hs

theorem valid_of_eqv (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure.valid_of_eqv pe h hr hs

variable {V : Type m} {C : Type n} [Category.{x} V] [Category.{y} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

include shared in
theorem eqvDenotes : SeedDenotes (Seed := Eqv (τ := τ) (Φ := Φ) pe) J M := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure.eqvDenotes pe J M shared

end General

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

theorem eqv_iff_valid_of_generated (hr : HasType Γ r L) (hs : HasType Γ s L)
    (gr : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hr))
    (gs : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hs)) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairCaseClosure.eqv_iff_valid_of_generated pe hr hs gr gs

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind

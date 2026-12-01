module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure

/-! # Soundness, packing and chosen readback with sum and empty sequencing

The three rules are the universal return-fusion equations
`denote_inl_boundReturn_sequencing`, `denote_inr_boundReturn_sequencing` and
`denote_abort_boundReturn_sequencing`. Together with the earlier seeds, the
extension is sound for the unchanged `Valid`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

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

theorem of_sum (h : Step Γ r s L) : Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.of_sum pe h

theorem of_binds (h : WithBinaryLetBind.Eqv pe Γ r s L) : Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.of_binds pe h

theorem pack_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.pack_eq_iff pe hr hs

theorem valid_of_eqv (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.valid_of_eqv pe h hr hs

variable {V : Type m} {C : Type n} [Category.{x} V] [Category.{y} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

/-- The new rules have one denotation at both endpoints in every coherent model. -/
theorem sum_denotes : SeedDenotes (Seed := Step (τ := τ) (Φ := Φ)) J M := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.sum_denotes J M

include shared in
theorem eqvDenotes : SeedDenotes (Seed := Eqv (τ := τ) (Φ := Φ) pe) J M := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.eqvDenotes pe J M shared

end General

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

theorem eqv_iff_valid_of_generated (hr : HasType Γ r L) (hs : HasType Γ s L)
    (gr : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hr))
    (gs : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (pack pe hs)) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure.eqv_iff_valid_of_generated pe hr hs gr gs

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairBindClosure

/-! # Generated binary let at arbitrary captures with an effectful fixture -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns (CaptureCallTerm)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind (presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)
open PackedLetComposition PackedLet2Composition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Eqv (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe

theorem includeBind {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ} (h : BinaryLetBind.Step Δ r s K) :
    S Δ r s K := PairBindClosure.of_bind pe h

theorem includePair {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ} (h : Paper.WithPairReturns.Step Δ r s K) :
    S Δ r s K := PairBindClosure.of_pairReturn pe h

variable {Γ : VCtx τ} {L : LCtx τ}

theorem pack_let₂ {A B : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hr : HasType (B :: A :: Γ) r L) :
    packedBoundArrow S (HasType.let₂ ha hr) =
      ofRegion S (retainRegion_typed ha) ≫
        ofRegion S (Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType Γ) A B) ≫ packedBoundArrow S hr :=
  PackedLet2Composition.pack_let₂ P (includeBind pe) ha hr

theorem generated_pack_let₂ {A B : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hr : HasType (B :: A :: Γ) r L)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)))
    (gr : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (HasType.let₂ ha hr)) :=
  PackedLet2Composition.generated_pack_let₂ P (includeBind pe) ha hr ga gr

variable (p q : Φ)

local notation "X" => (instrSrc p : τ)
local notation "Y" => (instrSrc q : τ)
local notation "Aₜ" => (instrTrg p : τ)
local notation "Bₜ" => (instrTrg q : τ)

theorem scrutinee_call : CaptureCallTerm [Y, X] (.pair (.op p (.var 1)) (.op q (.var 0)) : Tm Φ)
    (Silmaril.product Aₜ Bₜ) :=
  .pair (.call p (i := 1) rfl) (.call q (i := 0) rfl)

theorem body_call : CaptureCallTerm [Bₜ, Aₜ, Y, X] (.pair (.var 0) (.pair (.var 1) (.var 3)) : Tm Φ)
    (Silmaril.product Bₜ (Silmaril.product Aₜ X)) :=
  .pair (.var (i := 0) rfl) (.pair (.var (i := 1) rfl) (.var (i := 3) rfl))

theorem letTwo_typed : HasType [Y, X] (letTwo p q) [(Silmaril.product Bₜ (Silmaril.product Aₜ X) : τ)] :=
  .let₂ (scrutinee_call (τ := τ) p q).typed (.br rfl (body_call (τ := τ) p q).typed)

theorem sequenced_typed : HasType [Y, X] (sequenced p q) [(Silmaril.product Bₜ (Silmaril.product Aₜ X) : τ)] :=
  .let₁ (.op (.var (i := 1) rfl)) (.let₁ (.op (.var (i := 1) rfl)) (.br rfl (body_call (τ := τ) p q).typed))

set_option backward.isDefEq.respectTransparency false in
theorem letTwo_generated : Generated S (packedBoundArrow S (letTwo_typed (τ := τ) p q)) :=
  generated_pack_let₂ pe (scrutinee_call (τ := τ) p q).typed (.br rfl (body_call (τ := τ) p q).typed)
    (PackedPairCallGeneration.generated_pack_of P (includePair pe) (scrutinee_call p q))
    (PackedPairCallGeneration.generated_pack_of P (includePair pe) (body_call p q))

set_option backward.isDefEq.respectTransparency false in
theorem sequenced_generated : Generated S (packedBoundArrow S (sequenced_typed (τ := τ) p q)) := by
  refine generated_pack_let P (.op (.var (i := 1) rfl)) (.let₁ (.op (.var (i := 1) rfl)) (.br rfl (body_call (τ := τ) p q).typed))
    (PackedPairCallGeneration.generated_pack_of P (includePair pe) (.call (Γ := [Y, X]) p (i := 1) rfl)) ?_
  exact generated_pack_let P (.op (.var (i := 1) rfl)) (.br rfl (body_call (τ := τ) p q).typed)
    (PackedPairCallGeneration.generated_pack_of P (includePair pe) (.call (Γ := [Aₜ, Y, X]) q (i := 1) rfl))
    (PackedPairCallGeneration.generated_pack_of P (includePair pe) (body_call p q))

set_option backward.isDefEq.respectTransparency false in
/-- The pair of calls is retained once, the record is reassociated, then the
body reads the two fields and the older capture. -/
theorem pack_letTwo :
    packedBoundArrow S (letTwo_typed (τ := τ) p q) =
      ofRegion S (retainRegion_typed (scrutinee_call (τ := τ) p q).typed) ≫
        ofRegion S (Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType [Y, X]) Aₜ Bₜ) ≫
          packedBoundArrow S (HasType.br (L := [(Silmaril.product Bₜ (Silmaril.product Aₜ X) : τ)]) (ℓ := 0) rfl
            (body_call (τ := τ) p q).typed) :=
  pack_let₂ pe (scrutinee_call (τ := τ) p q).typed (.br rfl (body_call (τ := τ) p q).typed)

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε) (p q : Ψ)

theorem eqv_iff_valid :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Eqv pe [instrSrc q, instrSrc p] (letTwo p q) (sequenced p q)
        [(Silmaril.product (instrTrg q) (Silmaril.product (instrTrg p) (instrSrc p)) : Ty κ)] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid (letTwo_typed (τ := Ty κ) p q) (sequenced_typed p q) :=
  PairBindClosure.eqv_iff_valid_of_generated pe _ _ (letTwo_generated pe p q) (sequenced_generated pe p q)

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example

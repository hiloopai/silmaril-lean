module

public import Silmaril.SSA.Isotope.LambdaSSA.FreeCode.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Complete.Small.Thms

/-! # Soundness, completeness and migration for the free-code relation

* `eqv_of_paper` and `ofRegion_eq_of_paper` migrate every derivation of the
  legacy default `Paper.Eqv`.
* `sound` holds at every universe.
* `eqv_iff_valid` (`κ : Type`) and `eqv_iff_valid₁` (`κ : Type 1`), with
  instructions in `Type`, give completeness for every exactly typed pair, and
  `ofRegion_eq_iff_valid`, `ofRegion_eq_iff_valid₁` state it on classes.
* `eqv_iff_closure` and `eqv_iff_closure₁` show that the choice of purity
  annotation for the closure does not matter at these universes.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.FreeCode

open Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  (Values.Presented.noInstructions)

universe u v w

section General

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)}

/-- Migration: every derivation of the legacy default relation is a free-code derivation. -/
theorem eqv_of_paper {r s : Region Φ} (h : Region.Paper.Eqv Γ r s L) : Eqv Γ r s L :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Region.Paper.Extension.Singleton.Uniformity.closed.contextual (.paper h)

theorem ofRegion_eq_of_paper {a b : Typed Φ Γ L} (h : Region.Paper.Eqv Γ a.val b.val L) :
    ofRegion a = ofRegion b :=
  Quotient.sound (eqv_of_paper h)

/-- The free-code relation is sound for the unchanged `Valid` at every universe. -/
theorem valid_of_eqv {r s : Region Φ} (h : Eqv Γ r s L) (hr : Region.HasType Γ r L)
    (hs : Region.HasType Γ s L) : Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.valid_of_eqv false h hr hs

theorem sound {a b : Typed Φ Γ L} (h : ofRegion a = ofRegion b) : Valid a b :=
  valid_of_eqv (Quotient.exact h) a.prop b.prop

end General

section Small

variable {κ Φ : Type} [HasTy Φ (Ty κ)] {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)}

/-- Completeness at small free codes. -/
theorem eqv_iff_valid {r s : Region Φ} (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.eqv_iff_valid_small false hr hs

theorem ofRegion_eq_iff_valid {a b : Typed Φ Γ L} : ofRegion a = ofRegion b ↔ Valid a b :=
  Quotient.eq.trans (eqv_iff_valid a.prop b.prop)

/-- At small free codes the closure is independent of its purity annotation. -/
theorem eqv_iff_closure {ε : Type w} [HasEff Φ ε] (pe : ε) {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe Γ r s L :=
  (eqv_iff_valid hr hs).trans (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.eqv_iff_valid_small pe hr hs).symm

end Small

section Large

variable {κ : Type 1} {Φ : Type} [HasTy Φ (Ty κ)] {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)}

/-- Completeness at free codes over `κ : Type 1`. -/
theorem eqv_iff_valid₁ {r s : Region Φ} (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.eqv_iff_valid false hr hs

theorem ofRegion_eq_iff_valid₁ {a b : Typed Φ Γ L} : ofRegion a = ofRegion b ↔ Valid a b :=
  Quotient.eq.trans (eqv_iff_valid₁ a.prop b.prop)

theorem eqv_iff_closure₁ {ε : Type w} [HasEff Φ ε] (pe : ε) {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe Γ r s L :=
  (eqv_iff_valid₁ hr hs).trans (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.eqv_iff_valid pe hr hs).symm

end Large

end Silmaril.Isotope.LambdaSSA.FreeCode

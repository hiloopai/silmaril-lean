module

public import Silmaril.SSA.Isotope.LambdaSSA.Complete.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.FreeCode.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Region.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Region.Small.Thms

/-! # Soundness, completeness and migration for the complete relation

Import `Silmaril.SSA.Isotope.LambdaSSA.Complete.Thms` for the complete typed
equational theory of LambdaSSA regions over arbitrary type formers.

* `eqv_of_paper` and `ofRegion_eq_of_paper` include the legacy default `Paper.Eqv`.
* `valid_of_eqv` and `sound` hold at every universe.
* `eqv_iff_valid` (type codes in `Type`) and `eqv_iff_valid₁` (type codes in
  `Type 1`), with instructions in `Type`, give completeness for every exactly
  typed pair, and `ofRegion_eq_iff_valid` and `ofRegion_eq_iff_valid₁` state it
  on classes.
* `eqv_iff_closure` and `eqv_iff_closure₁` show that the purity annotation of
  the closure does not matter at these universes.
* `freeCode_eqv_iff` and `freeCode_ofRegion_eq_iff` identify the free-code
  facade with the case `τ = Ty κ`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Complete

open Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  (Values.Presented.noInstructions)

universe u v w

section General

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {Γ : VCtx τ} {L : LCtx τ}

/-- Every derivation of the legacy default relation is a complete derivation. -/
theorem eqv_of_paper {r s : Region Φ} (h : Region.Paper.Eqv Γ r s L) : Eqv Γ r s L :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Region.Paper.Extension.Singleton.Uniformity.closed.contextual (.paper h)

theorem ofRegion_eq_of_paper {a b : Typed Φ Γ L} (h : Region.Paper.Eqv Γ a.val b.val L) :
    ofRegion a = ofRegion b :=
  Quotient.sound (eqv_of_paper h)

/-- The complete relation is sound for the unchanged `Valid` at every universe. -/
theorem valid_of_eqv {r s : Region Φ} (h : Eqv Γ r s L) (hr : Region.HasType Γ r L)
    (hs : Region.HasType Γ s L) : Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.valid_of_eqv false h hr hs

theorem sound {a b : Typed Φ Γ L} (h : ofRegion a = ofRegion b) : Valid a b :=
  valid_of_eqv (Quotient.exact h) a.prop b.prop

end General

section Small

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ] {Γ : VCtx τ} {L : LCtx τ}

/-- Completeness with type codes and instructions in `Type`. -/
theorem eqv_iff_valid {r s : Region Φ} (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.binaryLetReturn_eqv_iff_valid_small false hr hs

theorem ofRegion_eq_iff_valid {a b : Typed Φ Γ L} : ofRegion a = ofRegion b ↔ Valid a b :=
  Quotient.eq.trans (eqv_iff_valid a.prop b.prop)

/-- The closure is independent of its purity annotation at these universes. -/
theorem eqv_iff_closure {ε : Type w} [HasEff Φ ε] (pe : ε) {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe Γ r s L :=
  (eqv_iff_valid hr hs).trans (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.binaryLetReturn_eqv_iff_valid_small pe hr hs).symm

end Small

section Large

variable {τ : Type 1} [TypeFormers τ] {Φ : Type} [HasTy Φ τ] {Γ : VCtx τ} {L : LCtx τ}

/-- Completeness with type codes in `Type 1` and instructions in `Type`. -/
theorem eqv_iff_valid₁ {r s : Region Φ} (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.binaryLetReturn_eqv_iff_valid false hr hs

theorem ofRegion_eq_iff_valid₁ {a b : Typed Φ Γ L} : ofRegion a = ofRegion b ↔ Valid a b :=
  Quotient.eq.trans (eqv_iff_valid₁ a.prop b.prop)

theorem eqv_iff_closure₁ {ε : Type w} [HasEff Φ ε] (pe : ε) {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    Eqv Γ r s L ↔ Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe Γ r s L :=
  (eqv_iff_valid₁ hr hs).trans (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.binaryLetReturn_eqv_iff_valid pe hr hs).symm

end Large

section FreeCode

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)] {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)}

/-- The free-code facade is the complete relation at `τ = Ty κ`. -/
theorem freeCode_eqv_iff {r s : Region Φ} : FreeCode.Eqv Γ r s L ↔ Eqv Γ r s L := Iff.rfl

theorem freeCode_ofRegion_eq_iff {a b : FreeCode.Typed Φ Γ L} :
    FreeCode.ofRegion a = FreeCode.ofRegion b ↔ ofRegion (τ := Ty κ) a = ofRegion b :=
  Quotient.eq.trans Quotient.eq.symm

end FreeCode

end Silmaril.Isotope.LambdaSSA.Complete

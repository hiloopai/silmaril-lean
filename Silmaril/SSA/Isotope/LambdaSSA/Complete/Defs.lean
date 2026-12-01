module

public import Silmaril.SSA.Isotope.LambdaSSA.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.Defs

/-! # Complete equations for exactly typed LambdaSSA regions

This is the recommended equational theory for exactly typed LambdaSSA regions
over any type formers. `Complete.Eqv` is the opt-in binary-let-return closure
`WithCaseBind.WithBinaryLetReturn.Eqv`, with every instruction treated as
effectful, so callers supply no purity annotation. With instructions in
`Type` and type codes in `Type` or `Type 1`, it coincides with the unchanged
`Valid` (`Complete.eqv_iff_valid`, `Complete.eqv_iff_valid₁`).

The legacy default `Paper.Eqv` is included (`Complete.eqv_of_paper`) but not
complete (`Complete.Example`). It is not redefined. The free-code facade
`FreeCode` is the special case `τ = Ty κ` (`Complete.freeCode_eqv_iff`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Complete

open Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  (Values.Presented.noInstructions)

universe u v

variable {τ : Type u} [TypeFormers τ] (Φ : Type v) [HasTy Φ τ]

/-- A region with an exact typing derivation at capture `Γ` and ordered exits `L`. -/
abbrev Typed (Γ : VCtx τ) (L : LCtx τ) : Type v :=
  {r : Region Φ // Region.HasType Γ r L}

variable {Φ}

/-- The complete relation: the binary-let-return closure in which every
instruction is effectful. -/
abbrev Eqv (Γ : VCtx τ) (r s : Region Φ) (L : LCtx τ) : Prop :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv (τ := τ) (Φ := Φ) false Γ r s L

/-- Equality of denotations in every model of the unchanged class of `Valid`. -/
abbrev Valid {Γ : VCtx τ} {L : LCtx τ} (a b : Typed Φ Γ L) : Prop :=
  Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid a.prop b.prop

/-- The complete relation on exactly typed regions. -/
def setoid (Γ : VCtx τ) (L : LCtx τ) : Setoid (Typed Φ Γ L) :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  { r := fun a b => Eqv Γ a.val b.val L
    iseqv := ⟨fun a => (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop a.prop).1 rfl,
      fun {a b} h => (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false b.prop a.prop).1 ((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop b.prop).2 h).symm,
      fun {a b c} h k => (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop c.prop).1
        (((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop b.prop).2 h).trans ((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false b.prop c.prop).2 k))⟩ }

/-- Classes of exactly typed regions under the complete relation. -/
abbrev Class (Φ : Type v) [HasTy Φ τ] (Γ : VCtx τ) (L : LCtx τ) : Type v :=
  Quotient (setoid (Φ := Φ) Γ L)

/-- The class of an exactly typed region. -/
abbrev ofRegion {Γ : VCtx τ} {L : LCtx τ} (a : Typed Φ Γ L) : Class Φ Γ L :=
  Quotient.mk _ a

end Silmaril.Isotope.LambdaSSA.Complete

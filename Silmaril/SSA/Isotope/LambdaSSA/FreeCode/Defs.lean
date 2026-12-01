module

public import Silmaril.SSA.Isotope.LambdaSSA.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.Defs

/-! # Complete equations for LambdaSSA regions over free type codes

This is the user-facing relation for exactly typed LambdaSSA regions whose
types are the free codes `Ty κ`. It is the opt-in binary-let-return closure
`WithCaseBind.WithBinaryLetReturn.Eqv`, with every instruction treated as
effectful. At `κ : Type` and `κ : Type 1`, with instructions in `Type`, it
coincides with the unchanged `Valid` (`FreeCode.eqv_iff_valid`).

The legacy default `Paper.Eqv` is included (`FreeCode.eqv_of_paper`), and is
not complete: see `FreeCode.Example`. Neither `Paper.Eqv` nor any other
existing relation is redefined, and nothing here is claimed for type formers
other than `Ty κ`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.FreeCode

open Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  (Values.Presented.noInstructions)

universe u v

variable {κ : Type u} (Φ : Type v) [HasTy Φ (Ty κ)]

/-- A region with an exact typing derivation at capture `Γ` and ordered exits `L`. -/
abbrev Typed (Γ : VCtx (Ty κ)) (L : LCtx (Ty κ)) : Type v :=
  {r : Region Φ // Region.HasType Γ r L}

variable {Φ}

/-- The complete free-code relation: the binary-let-return closure in which
every instruction is effectful. -/
abbrev Eqv (Γ : VCtx (Ty κ)) (r s : Region Φ) (L : LCtx (Ty κ)) : Prop :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv (τ := Ty κ) (Φ := Φ) false Γ r s L

/-- Equality of denotations in every model of the unchanged class of `Valid`. -/
abbrev Valid {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} (a b : Typed Φ Γ L) : Prop :=
  Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid a.prop b.prop

/-- The free-code relation on exactly typed regions. -/
def setoid (Γ : VCtx (Ty κ)) (L : LCtx (Ty κ)) : Setoid (Typed Φ Γ L) :=
  letI := Values.Presented.noInstructions (Φ := Φ)
  { r := fun a b => Eqv Γ a.val b.val L
    iseqv := ⟨fun a => (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop a.prop).1 rfl,
      fun {a b} h => (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false b.prop a.prop).1 ((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop b.prop).2 h).symm,
      fun {a b c} h k => (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop c.prop).1
        (((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false a.prop b.prop).2 h).trans ((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff false b.prop c.prop).2 k))⟩ }

/-- Classes of exactly typed regions under the free-code relation. -/
abbrev Class (Φ : Type v) [HasTy Φ (Ty κ)] (Γ : VCtx (Ty κ)) (L : LCtx (Ty κ)) : Type v :=
  Quotient (setoid (Φ := Φ) Γ L)

/-- The class of an exactly typed region. -/
abbrev ofRegion {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} (a : Typed Φ Γ L) : Class Φ Γ L :=
  Quotient.mk _ a

end Silmaril.Isotope.LambdaSSA.FreeCode

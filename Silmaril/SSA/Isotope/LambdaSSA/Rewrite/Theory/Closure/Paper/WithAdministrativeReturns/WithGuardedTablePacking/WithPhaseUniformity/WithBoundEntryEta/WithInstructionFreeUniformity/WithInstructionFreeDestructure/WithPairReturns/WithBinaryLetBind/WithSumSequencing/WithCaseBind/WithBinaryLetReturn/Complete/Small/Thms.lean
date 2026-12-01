module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Complete.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionSmallCodes

/-! # Region completeness at small free codes

At free codes `Ty κ` with `κ : Type` and instructions in `Type`, the chosen
model of the closure has objects in `Type`, below the `Type 1` objects that
the unchanged `Valid` quantifies over. The presentation-generic object lift
`Values.Presented.ObjectLift` lifts only the objects to `Type 1`, keeps the
homs, and preserves the value inclusion, tensor, coproducts, iteration and the
ordered exit coproduct. Its exact `RegionDenotes` transport, applied to this
closure's chosen model, instantiates `Valid` and returns to the original
denotations. Generation of every region then reads back to the quotient.

No syntax, `Eqv` or default is changed, and arbitrary `TypeFormers` are not
claimed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.CfgExample
  (twoRows twoRows_typed)

universe w

variable {κ : Type} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)

/-- Completeness at small free codes, at every exactly typed pair, with no premise. -/
theorem eqv_iff_valid_small {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}
    (hr : HasType Γ r L) (hs : HasType Γ s L) : Eqv pe Γ r s L ↔ Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionSmallCodes.eqv_iff_valid pe hr hs

/-- The nested CFG at small codes, against any exactly typed endpoint. -/
theorem CompleteExample.nested_eqv_iff_valid_small (A : Ty κ) {s : Region Ψ} (hs : HasType [A] s [A]) :
    Eqv pe [A] CompleteExample.nested s [A] ↔ Valid (CompleteExample.nested_typed A) hs :=
  eqv_iff_valid_small pe (CompleteExample.nested_typed A) hs

/-- The two-row CFG at small codes, against any exactly typed endpoint. -/
theorem CompleteExample.twoRows_eqv_iff_valid_small (A : Ty κ) {s : Region Ψ} (hs : HasType [A] s [A]) :
    Eqv pe [A] twoRows s [A] ↔ Valid (twoRows_typed A) hs :=
  eqv_iff_valid_small pe (twoRows_typed A) hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

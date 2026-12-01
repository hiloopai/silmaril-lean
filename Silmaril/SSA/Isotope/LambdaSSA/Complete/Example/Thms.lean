module

public import Silmaril.SSA.Isotope.LambdaSSA.Complete.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Fusion.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.EntryLet.Obstruction.Categorical.Validity.Thms

/-! # Examples for the complete relation

**Nonfree type formers.** Over the cardinal codes `Card`, the code `4` is
both `2 × 2` and `1 × 4`. The returned swap `swapRegion`, typed through
`2 × 2`, and the swapping destructure region `braidRegion`, typed through
`1 × 4`, have equal classes. The equality is derived directly, by moving the
return under the binary let (`WithBinaryLetReturn.return_let₂`), and then
gives their validity by soundness.

**Legacy incompleteness.** The standard counterexample moves a Unit-to-Unit
request across a two-label CFG over `Ty Empty`. The endpoints have equal
classes, but the legacy default `Paper.Eqv` separates them, so `Paper.Eqv` is
strictly smaller than `Complete.Eqv`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Complete.Example

open Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  (Values.Presented.noInstructions)
open Semantics.Categorical.Cardinal (Card code swapRegion swapRegion_typed)
open Region.Paper.EntryLetObstruction (U flatRequest movedRequest flatRequest_typed movedRequest_typed)
open Region.SequencingObstruction (Instruction)

section Cardinal

/-- The returned swap, typed by destructuring `4` as `2 × 2`. -/
abbrev swap : Typed Empty [code 4] [code 4] := ⟨swapRegion, swapRegion_typed⟩

/-- The swapping destructure region, typed by destructuring `4` as `1 × 4`. -/
abbrev braid : Typed Empty [code 4] [code 4] :=
  ⟨Region.Paper.TypeCategory.braidRegion, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.braidRegion_typed_one_four⟩

theorem swap_eqv_braid : Eqv [code 4] swapRegion Region.Paper.TypeCategory.braidRegion [code 4] :=
  letI := Values.Presented.noInstructions (Φ := Empty)
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.return_let₂ (A := code 2) (B := code 2) false (.var rfl)
    (show Tm.HasType _ _ (Silmaril.product (code 2) (code 2)) from .pair (.var rfl) (.var rfl))

/-- The two cardinal regions have the same class. -/
theorem ofRegion_swap_eq_braid : ofRegion swap = ofRegion braid :=
  Quotient.sound swap_eqv_braid

theorem swap_valid_braid : Valid swap braid :=
  sound ofRegion_swap_eq_braid

end Cardinal

section Legacy

/-- The flat request as an exactly typed region. -/
abbrev flat : Typed Instruction [U] [U] := ⟨flatRequest, flatRequest_typed.hasType⟩

/-- The request moved before the CFG as an exactly typed region. -/
abbrev moved : Typed Instruction [U] [U] := ⟨movedRequest, movedRequest_typed.hasType⟩

theorem flat_valid_moved : Valid flat moved :=
  Region.Paper.EntryLetObstruction.flatRequest_valid_and_arrow_ne_moved.1

/-- The complete relation identifies the two endpoints. -/
theorem ofRegion_flat_eq_moved : ofRegion flat = ofRegion moved :=
  ofRegion_eq_iff_valid.2 flat_valid_moved

/-- The legacy default relation separates them. -/
theorem not_paper_eqv : ¬ Region.Paper.Eqv [U] flatRequest movedRequest [U] :=
  Region.Paper.EntryLetObstruction.flatRequest_ne_moved

/-- The legacy default relation is not complete. -/
theorem paper_incomplete :
    ∃ a b : Typed Instruction [U] [U], Valid a b ∧ ¬ Region.Paper.Eqv [U] a.val b.val [U] :=
  ⟨flat, moved, flat_valid_moved, not_paper_eqv⟩

/-- The legacy default relation is strictly included in the complete relation. -/
theorem paper_lt_complete :
    (∀ {r s : Region Instruction}, Region.Paper.Eqv [U] r s [U] → Eqv [U] r s [U]) ∧
      ∃ r s : Region Instruction, Eqv [U] r s [U] ∧ ¬ Region.Paper.Eqv [U] r s [U] :=
  ⟨eqv_of_paper, flatRequest, movedRequest, Quotient.exact ofRegion_flat_eq_moved, not_paper_eqv⟩

end Legacy

end Silmaril.Isotope.LambdaSSA.Complete.Example

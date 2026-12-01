module

public import Silmaril.SSA.Isotope.LambdaSSA.FreeCode.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.EntryLet.Obstruction.Categorical.Validity.Thms

/-! # The legacy reflection counterexample in the free-code relation

The standard counterexample `flatRequest_valid_and_arrow_ne_moved` moves a
Unit-to-Unit request across a two-label CFG at the singleton Unit input and
exit over `Ty Empty`. Both endpoints are valid-equal, but the legacy default
`Paper.Eqv` separates them. Their free-code classes are equal, so `Paper.Eqv`
is strictly smaller than the free-code relation and is not complete.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.FreeCode.Example

open Region.Paper.EntryLetObstruction (U flatRequest movedRequest flatRequest_typed movedRequest_typed)
open Region.SequencingObstruction (Instruction)

/-- The flat request as an exactly typed region. -/
abbrev flat : Typed Instruction [U] [U] := ⟨flatRequest, flatRequest_typed.hasType⟩

/-- The request moved before the CFG as an exactly typed region. -/
abbrev moved : Typed Instruction [U] [U] := ⟨movedRequest, movedRequest_typed.hasType⟩

theorem flat_valid_moved : Valid flat moved :=
  Region.Paper.EntryLetObstruction.flatRequest_valid_and_arrow_ne_moved.1

/-- The free-code relation identifies the two endpoints. -/
theorem ofRegion_flat_eq_moved : ofRegion flat = ofRegion moved :=
  ofRegion_eq_iff_valid.2 flat_valid_moved

/-- The legacy default relation separates them. -/
theorem not_paper_eqv : ¬ Region.Paper.Eqv [U] flatRequest movedRequest [U] :=
  Region.Paper.EntryLetObstruction.flatRequest_ne_moved

/-- The legacy default relation is not complete for exactly typed free-code regions. -/
theorem paper_incomplete :
    ∃ a b : Typed Instruction [U] [U], Valid a b ∧ ¬ Region.Paper.Eqv [U] a.val b.val [U] :=
  ⟨flat, moved, flat_valid_moved, not_paper_eqv⟩

end Silmaril.Isotope.LambdaSSA.FreeCode.Example

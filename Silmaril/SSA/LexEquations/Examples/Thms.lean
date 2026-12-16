module

public import Silmaril.SSA.LexEquations.Examples.Defs
import Silmaril.Proofs.SSA.LexEquations.Examples

/-! # Checks on the limits of impure substitution -/

public section

namespace SSA.LexEquations.Examples

/-- This slot can supply an upper-bound expression. -/
theorem impure_occurrence : Scoped slot (Tm.var (ε := .imp) .z) := .inr rfl

/-- It cannot supply the pure argument of a branch. -/
theorem rejected_branch : ¬ ScopedRegion slot (.br (L := [.unit]) .z (.var .z)) := by
  simp [ScopedRegion, Scoped, slot]

/-- The intrinsic substitution computes directly to the effectful instruction. -/
theorem substitute_call : image.term (.var .z) impure_occurrence = call := rfl

/-- In the port all variables are values. This equation uses only the paper terminal rule. -/
theorem pure_unit_slot : ExprEq .paper (.var .z : Tm sig .imp [.unit] .unit) .unit := by
  simpa only [Tm.up] using ExprEq.step (F := .paper)
    (.terminal (.var .z : Tm sig .pure [.unit] .unit) .unit) (Fragment.fits_up _ _) (Fragment.fits_up _ _)

/-- The instruction and unit have different relational denotations. -/
theorem call_ne_unit : ¬ Eqv call .unit :=
  Proofs.call_ne_unit

/-- Changing a pure hypothesis to impure and substituting can invalidate an equation. -/
theorem substitution_breaks_terminal :
    ¬ Eqv (image.term (.var .z) impure_occurrence) (image.term .unit trivial) :=
  call_ne_unit

/-- A let executes its image even when the body has no occurrences. -/
theorem discard_ne_unit : ¬ Eqv (.let_ call .unit) (.unit : Tm sig .imp [] .unit) :=
  Proofs.discard_ne_unit

/-- Syntactic replacement in an unused slot need not agree with executing the image first. -/
theorem substitution_differs_from_let :
    ¬ Eqv (.let_ call .unit) (image.term (.unit : Tm sig .imp [.unit] .unit) trivial) :=
  discard_ne_unit

end SSA.LexEquations.Examples

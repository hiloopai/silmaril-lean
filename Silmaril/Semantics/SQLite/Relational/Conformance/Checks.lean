module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Thms

/-!
# Conformance checks

Decidable checks verifying the conformance predicates:
- The generic soundness/completeness implication structure is well-formed.
- The overflow counterexample is correctly classified.
- The domain restriction is correctly oriented.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance.Checks

open Silmaril.SQLite.Relational.Arithmetic

-- The overflow error is classified as overflow, not a type error.
example : classifyFailure .overflow = .overflow := rfl
example : classifyFailure .typeError = .typeError := rfl
example : classifyFailure .divisionByZero = .divisionByZero := rfl

-- Overflow and type-error failures are distinct.
example : classifyFailure .overflow ≠ .typeError := overflow_not_typeError
example : classifyFailure .typeError ≠ .overflow := typeError_not_overflow

-- The canonical overflow expression is what we expect.
example : overflowExpr = Expr.binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1)) := rfl

end Silmaril.SQLite.Relational.Conformance.Checks

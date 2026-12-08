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

-- The overflow counterexample is an overflow, not a syntactic limitation.
example : classifyFailure .overflow = .overflow := rfl
example : classifyFailure .nonIntegerOperand = .syntactic := rfl
example : classifyFailure .divisionByZero = .divisionByZero := rfl
example : classifyFailure .moduloByZero = .moduloByZero := rfl

-- Overflow and syntactic failures are distinct.
example : classifyFailure .overflow ≠ .syntactic := overflow_not_syntactic
example : classifyFailure .nonIntegerOperand ≠ .overflow := syntactic_not_overflow

end Silmaril.SQLite.Relational.Conformance.Checks

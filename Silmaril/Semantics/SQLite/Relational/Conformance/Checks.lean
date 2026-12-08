module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Thms

/-!
# Conformance checks

Kernel-checked structural facts about the conformance predicates and
failure classification.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance.Checks

-- Classification of each error kind.
example : classifyFailure .overflow = .overflow := rfl
example : classifyFailure .typeError = .typeError := rfl
example : classifyFailure .divisionByZero = .divisionByZero := rfl

-- Failure sources are distinct.
example : classifyFailure .overflow ≠ .typeError := overflow_not_typeError
example : classifyFailure .typeError ≠ .overflow := typeError_not_overflow
example : classifyFailure .overflow ≠ .divisionByZero := overflow_not_divisionByZero

end Silmaril.SQLite.Relational.Conformance.Checks

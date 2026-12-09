module

import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.Wrapper.Tests

private def full : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
    axioms := requiredAxioms
    theorems := requiredTheorems }

example : requiredAxioms.length = 6 := by decide
example : requiredTheorems.length = 29 := by decide
example : check full = true := by decide
example : check { full with theorems := requiredTheorems.reverse } = true := by decide

-- The first matching arity controls the wrapper.
example : check { full with arities := ("IF", 4) :: full.arities } = false := by decide
example : check { full with arities := full.arities ++ [("IF", 4)] } = true := by decide
example : check { full with arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2)] } = false := by decide

private def missingCaseTheorem : Context :=
  { full with theorems := requiredTheorems.filter (· != CaseSplit.casesTheorem) }

example : check missingCaseTheorem = false := by decide
example : check { missingCaseTheorem with axioms := CaseSplit.casesTheorem :: full.axioms } =
    false := by decide
example : check { full with axioms := full.axioms.take 5 } = false := by decide

example : CaseSplit.Obligations full := ((check_iff full).mp (by decide)).caseSplit

#print axioms check_iff
#print axioms Facts.caseSplit

end Silmaril.Milawa.Level4.Wrapper.Tests

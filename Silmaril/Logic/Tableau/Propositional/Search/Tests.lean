module

import Silmaril.Logic.Tableau.Propositional.Search.Thms
meta import Silmaril.Logic.Tableau.Propositional.Search.Defs
meta import Silmaril.Logic.Tableau.Propositional.Defs
meta import Silmaril.Logic.Institution.Examples.Propositional

/-! # Finite-search regressions and completeness audits -/

namespace Silmaril.Logic.Tableau.Propositional.Search.Tests

open Silmaril.Logic.Institution.Examples.PL (Formula)

private def p : Formula Nat := .var 0
private def q : Formula Nat := .var 1

-- Both sides of the true disjunction must close.
private def branching : Branch Nat := Branch.ofEntailment [.or p q] (.or q p)

#guard match branching.findCertificate with
  | some c => c.check branching
  | none => false

-- The second child stays open after the first child closes.
private def satisfiable : Branch Nat := Branch.ofEntailment [.or p q] p

#guard satisfiable.findCertificate.isNone

#print axioms Branch.findCertificate_spec
#print axioms Branch.exists_certificate_iff
#print axioms Branch.exists_entailment_certificate_iff

end Silmaril.Logic.Tableau.Propositional.Search.Tests

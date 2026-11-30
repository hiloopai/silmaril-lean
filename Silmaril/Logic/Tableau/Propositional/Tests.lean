module

import Silmaril.Logic.Tableau.Propositional.Thms

/-! # Replay regressions for signed propositional tableaux -/

namespace Silmaril.Logic.Tableau.Propositional.Tests

open Silmaril.Logic.Institution.Examples.PL (Formula room)

private def p : Formula Nat := .var 0
private def q : Formula Nat := .var 1

-- The true disjunction creates two branches. Each closes with a different complementary pair.
private def commutativity : Branch Nat := Branch.ofEntailment [.or p q] (.or q p)

private def commutativityCertificate : Certificate :=
  .step (.step (.step (.split (.step .close) (.step .close))))

example : commutativityCertificate.check commutativity = true := rfl

-- This branch needs a split, so claiming closure at that node is rejected.
example : (Certificate.step (.step (.step .close))).check commutativity = false := rfl

-- Here the left child closes but the right child gives a model with `q` true and `p` false.
private def openBranch : Branch Nat := Branch.ofEntailment [.or p q] p

example : (Certificate.step (.step (.split (.step .close) (.step .close)))).check openBranch =
    false := rfl

example : (room Nat).Entails {ψ | ψ ∈ [Formula.or p q]} (.or q p) :=
  Certificate.check_entails (c := commutativityCertificate) (Γ := [.or p q]) rfl

-- With empty premises, the checker refutes the assertion that `p → p` is false.
example : (room Nat).Entails ∅ (.imp p p) :=
  Certificate.check_valid (c := .step (.step (.step .close))) rfl

#print axioms Branch.next_iff
#print axioms Certificate.check_sound
#print axioms Certificate.check_entails
#print axioms Certificate.check_valid

end Silmaril.Logic.Tableau.Propositional.Tests

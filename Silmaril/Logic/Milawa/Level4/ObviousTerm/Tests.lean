module

import Silmaril.Logic.Milawa.Level4.ObviousTerm.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.ObviousTerm.Tests

open AuxSplit (ifTerm literal notTerm)
open Formula (pequal pnot)

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms
  theorems := Wrapper.requiredTheorems

private def tag : String := "CLAUSE.OBVIOUS-TERM-BLDR"
private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth
private def zero : Term := .quote (.nat 0)
private def pair : Term := .quote (.cons .nil .nil)

private def guard (t : Term) : Bool := sourceOk seed tag (literal t) [] true

example : guard zero = true := by decide
example : guard pair = true := by decide
example : guard qt = true := by decide
example : guard (notTerm qnil) = true := by decide
example : guard (ifTerm ⟨qnil, qnil, qt⟩) = true := by decide
example : guard (.call "EQUAL" (.cons qnil (.cons qnil .nil))) = true := by decide
example : guard (.call "IFF" (.cons qnil (.cons qnil .nil))) = true := by decide
example : guard qnil = false := by decide
example : guard (.var "X") = false := by decide
example : guard (notTerm qt) = false := by decide
example : guard (notTerm (notTerm qnil)) = false := by decide
example : guard (ifTerm ⟨qnil, qt, qnil⟩) = false := by decide
example : guard (.call "IFF" (.cons qt (.cons qnil .nil))) = false := by decide
example : sourceOk {} tag (literal zero) [] true = true := by decide
example : sourceOk {} tag (literal (notTerm qnil)) [] true = false := by decide
example : sourceOk seed tag (pnot (pequal qnil zero)) [] true = false := by decide
example : sourceOk seed tag (literal zero) [literal qt] true = false := by decide
example : sourceOk seed tag (literal zero) [] false = false := by decide
example : sourceOk seed "OTHER" (literal zero) [] true = false := by decide

example : ∃ appeal, Level1.level.Accepts seed appeal (literal (notTerm qnil)) :=
  witness (method := tag) (premises := []) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)

example : ∃ appeal, Level1.level.Accepts seed appeal (literal pair) :=
  witness (method := tag) (premises := []) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)

#print axioms obvious_iff
#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.ObviousTerm.Tests

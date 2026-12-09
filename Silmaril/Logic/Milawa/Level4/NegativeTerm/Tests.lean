module

import Silmaril.Logic.Milawa.Level4.NegativeTerm.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.NegativeTerm.Tests

open Formula (pequal)
open AuxSplit (notTerm)

private def x : Term := .lambda ["X"] (.var "X") (.cons (.var "Y") .nil)
private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth
private def binary (name : String) (a b : Term) : Term := .call name (.cons a (.cons b .nil))
private def invert (a : Term) : Term := .call "IF" (.cons a (.cons qnil (.cons qt .nil)))

private def forms : List (Term → Term) :=
  [notTerm, invert, binary "EQUAL" qnil, (binary "EQUAL" · qnil),
    binary "IFF" qnil, (binary "IFF" · qnil)]

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms
  theorems := Wrapper.requiredTheorems

private def single : String := "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR"
private def double : String := "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR"

example : (forms.all fun f => sourceOk seed single (pequal (f x) (notTerm x)) [] true) = true := by
  decide

example : (forms.all fun f => forms.all fun g =>
    sourceOk seed double (pequal (f (g x)) (notTerm (notTerm x))) [] true) = true := by decide

example : negativeGuts (binary "EQUAL" qnil qnil) = some qnil := by decide
example : negativeGuts (binary "IFF" qnil qnil) = some qnil := by decide
example : negativeGuts (binary "IFF" x qt) = none := by decide
example : negativeGuts (.call "NOT" (.cons x (.cons qnil .nil))) = none := by decide
example : negativeGuts (.call "IF" (.cons x (.cons qt (.cons qnil .nil)))) = none := by decide

example : sourceOk seed single (pequal (invert x) (notTerm qt)) [] true = false := by decide
example : sourceOk seed single (pequal (invert x) (notTerm x)) [pequal x x] true = false := by decide
example : sourceOk seed double (pequal (invert x) (notTerm (notTerm x))) [] true = false := by decide
example : sourceOk seed double (pequal (invert (notTerm x)) x) [] true = false := by decide
example : sourceOk seed single (pequal (invert x) (notTerm x)) [] false = false := by decide

example : sourceOk { seed with arities := [("IF", 3)] } single
    (pequal (invert x) (notTerm x)) [] true = true := by decide

example : Wrapper.check { seed with arities := [("IF", 3)] } = false := by decide

example : sourceOk { seed with arities := [("IF", 3)] } double
    (pequal (invert (binary "IFF" x qnil)) (notTerm (notTerm x))) [] true = false := by decide

example : ∃ appeal, Level1.level.Accepts seed appeal (pequal (invert (binary "IFF" x qnil))
    (notTerm (notTerm x))) :=
  witness (method := double) (premises := []) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)

#print axioms sourceOk_iff
#print axioms negativeGuts_wellFormed
#print axioms standardize
#print axioms standardizeDouble
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.NegativeTerm.Tests

module

import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.EvalLemmas.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.EvalLemmas.Tests

open Formula (pequal)
open AuxSplit (Branches ifTerm)

private def missing : Term := .call "UNUSED" Arguments.nil
private def t : Term := .var "TEST"
private def yes : Term := .var "YES"
private def no : Term := .var "NO"
private def result : Term := .quote (.nat 23)
private def zero : Term := .quote (.nat 0)
private def pair : Term := .quote (.cons .nil .nil)
private def qnil : Term := .quote .nil
private def terms : Branches := ⟨t, yes, no⟩
private def claim : Formula := pequal (ifTerm terms) result

private def whenTrue : String := "EVAL-LEMMA-1-BLDR"
private def whenNil : String := "EVAL-LEMMA-2-BLDR"

example : sourceOk {} whenTrue claim [pequal t zero, pequal yes result] true = true := by decide
example : sourceOk {} whenTrue claim [pequal t pair, pequal yes result] true = true := by decide
example : sourceOk {} whenNil claim [pequal t qnil, pequal no result] true = true := by decide
example : sourceOk {} whenTrue claim [pequal t qnil, pequal yes result] true = false := by decide
example : sourceOk {} whenNil claim [pequal t zero, pequal no result] true = false := by decide
example : sourceOk {} whenTrue claim [pequal t yes, pequal yes result] true = false := by decide
example : sourceOk {} whenTrue claim [pequal yes result, pequal t zero] true = false := by decide
example : sourceOk {} whenNil claim [pequal t qnil, pequal result no] true = false := by decide
example : sourceOk {} whenNil claim [pequal t qnil, pequal no result] false = false := by decide

example : sourceOk {} whenTrue (pequal (ifTerm ⟨t, yes, missing⟩) result)
    [pequal t zero, pequal yes result] true = false := by decide

example : sourceOk {} whenNil (pequal (ifTerm ⟨t, missing, no⟩) result)
    [pequal t qnil, pequal no result] true = false := by decide

example : sourceOk { arities := [("UNUSED", 0)] } whenNil (pequal (ifTerm ⟨t, missing, no⟩) result)
    [pequal t qnil, pequal no result] true = true := by decide

private def test : Formula := pequal t zero
private def branch : Formula := pequal yes result

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms ++ [test, branch]
  theorems := Wrapper.requiredTheorems

example : ∃ appeal, Level1.level.Accepts seed appeal claim := by
  apply witness (method := whenTrue) (premises := [test, branch]) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)
  intro f mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact Level1.level_contract (input := .node .axiom test [] .none) (by rfl)
  · obtain rfl := List.mem_singleton.mp h
    exact Level1.level_contract (input := .node .axiom branch [] .none) (by rfl)

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.EvalLemmas.Tests

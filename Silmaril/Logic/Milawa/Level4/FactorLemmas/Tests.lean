module

import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.FactorLemmas.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.FactorLemmas.Tests

open AuxSplit (Branches ifTerm literal)
open Formula (pequal por)

private def test : Term := .var "COND"
private def value : Term := .var "VALUE"
private def yes : Term := .var "YES"
private def no : Term := .var "NO"
private def missing : Term := .call "UNUSED" .nil
private def result : Term := .var "RESULT"
private def p : Formula := literal (.var "P")
private def q : Formula := pequal yes no
private def bs : Branches := ⟨test, yes, no⟩
private def claim : Formula := por p (pequal (ifTerm bs) result)
private def nonNil : String := "CLAUSE.FACTOR-BLDR-LEMMA-1"
private def nilCase : String := "CLAUSE.FACTOR-BLDR-LEMMA-2"
private def testEquality : Formula := por p (pequal test value)
private def branchEquality : Formula := por p (pequal yes result)
private def condition : Formula := por p (literal value)
private def nonNilPremises : List Formula := [condition, testEquality, branchEquality]
private def nilPremises : List Formula :=
  [por p (pequal value (.quote .nil)), testEquality, por p (pequal no result)]

example : sourceOk {} nonNil claim nonNilPremises true = true := by decide
example : sourceOk {} nilCase claim nilPremises true = true := by decide
example : sourceOk {} nonNil claim nilPremises true = false := by decide
example : sourceOk {} nilCase claim nonNilPremises true = false := by decide
example : sourceOk {} nonNil claim nonNilPremises.reverse true = false := by decide
example : sourceOk {} nonNil claim nonNilPremises false = false := by decide

example : sourceOk {} nonNil claim [por q (literal value), testEquality, branchEquality] true =
    false := by decide

example : sourceOk {} nonNil claim [condition, por p (pequal value test), branchEquality] true =
    false := by decide

example : sourceOk {} nonNil (por p (pequal (ifTerm ⟨test, yes, missing⟩) result))
    nonNilPremises true = false := by decide

example : sourceOk { arities := [("UNUSED", 0)] } nonNil
    (por p (pequal (ifTerm ⟨test, yes, missing⟩) result)) nonNilPremises true = true := by decide

example : sourceOk {} nilCase (por p (pequal (ifTerm ⟨test, missing, no⟩) result))
    nilPremises true = false := by decide

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms ++ nonNilPremises
  theorems := Wrapper.requiredTheorems

example : ∃ appeal, Level1.level.Accepts seed appeal claim := by
  apply witness (method := nonNil) (premises := nonNilPremises) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)
  intro f hf
  simp only [nonNilPremises, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact Level1.level_contract (input := .node .axiom condition [] .none) (by rfl)
  · exact Level1.level_contract (input := .node .axiom testEquality [] .none) (by rfl)
  · exact Level1.level_contract (input := .node .axiom branchEquality [] .none) (by rfl)

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.FactorLemmas.Tests

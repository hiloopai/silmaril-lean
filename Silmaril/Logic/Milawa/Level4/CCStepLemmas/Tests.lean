module

import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.CCStepLemmas.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.CCStepLemmas.Tests

open Formula (pequal pnot por)
open ReplaceLiteral (literal)

private def a : Term := .lambda ["X"] (.var "X") (.cons (.var "Y") .nil)
private def b : Term := .var "B"
private def l : Formula := literal (.var "L")
private def r : Formula := pequal (.var "R") (.var "S")

example : sourceOk "RW.CCSTEP-LEMMA-1" (por (por (literal a) l) r)
    [por l (por (literal b) r), por (por l r) (equivalent a b)] true = true := by decide

example : sourceOk "RW.CCSTEP-LEMMA-2" (por (literal a) l)
    [por l (literal b), por l (equivalent a b)] true = true := by decide

example : sourceOk "RW.CCSTEP-LEMMA-3" (por (literal a) r)
    [por (literal b) r, por r (equivalent a b)] true = true := by decide

example : sourceOk "RW.CCSTEP-LEMMA-4" (por (literal a) r)
    [literal b, por r (equivalent a b)] true = true := by decide

example : sourceOk "RW.CCSTEP-LEMMA-1" (por (por (literal a) l) r)
    [por l (por (literal b) r), por (por r l) (equivalent a b)] true = false := by decide

example : sourceOk "RW.CCSTEP-LEMMA-1" (por (literal a) (por l r))
    [por l (por (literal b) r), por (por l r) (equivalent a b)] true = false := by decide

example : sourceOk "RW.CCSTEP-LEMMA-2" (por (literal a) l)
    [por l (equivalent a b), por l (literal b)] true = false := by decide

example : sourceOk "RW.CCSTEP-LEMMA-2" (por (literal a) l)
    [por l (literal b), por l (equivalent b a)] true = false := by decide

example : sourceOk "RW.CCSTEP-LEMMA-3" (por (literal a) r)
    [por r (literal b), por r (equivalent a b)] true = false := by decide

example : sourceOk "RW.CCSTEP-LEMMA-4" (por (literal a) r)
    [literal b, por r (equivalent a b), r] true = false := by decide

example : sourceOk "RW.CCSTEP-LEMMA-4" (por (literal a) r)
    [literal b, por r (equivalent a b)] false = false := by decide

private def oldClause : Formula := por l (por (literal b) r)
private def row : Formula := por (por l r) (equivalent a b)

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms ++ [oldClause, row]
  theorems := Wrapper.requiredTheorems

private theorem oldDerives : Level1.Derives seed oldClause :=
  Level1.level_contract (input := .node .axiom oldClause [] .none) (by rfl)

private theorem rowDerives : Level1.Derives seed row :=
  Level1.level_contract (input := .node .axiom row [] .none) (by rfl)

example : ∃ appeal, Level1.level.Accepts seed appeal (por (por (literal a) l) r) := by
  apply witness (method := "RW.CCSTEP-LEMMA-1") (premises := [oldClause, row]) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)
  intro f mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact oldDerives
  · exact (List.mem_singleton.mp h).symm ▸ rowDerives

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.CCStepLemmas.Tests

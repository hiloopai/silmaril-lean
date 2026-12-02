module

import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.IffLiteral.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.IffLiteral.Tests

open Formula (pequal pnot por)
open ReplaceLiteral (literal)

private def a : Term := .lambda ["X"] (.var "X") (.cons (.var "Y") .nil)
private def b : Term := .var "B"
private def p : Formula := pnot (pequal (.var "P") (.quote .nil))
private def q : Formula := por (pequal (.var "Q") (.quote .nil)) (literal b)

example : sourceOk "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (literal a)
    [literal b, equivalent a b] true = true := by decide

example : sourceOk "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (por p (literal a))
    [por p (literal b), por p (equivalent a b)] true = true := by decide

example : sourceOk "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR" (por (literal a) p)
    [por p (literal b), equivalent a b] true = true := by decide

example : sourceOk "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR" (por (por (literal a) p) q)
    [por p (por (literal b) q), equivalent a b] true = true := by decide

example : sourceOk "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (literal a)
    [equivalent a b, literal b] true = false := by decide

example : sourceOk "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (literal a)
    [literal b, equivalent b a] true = false := by decide

example : sourceOk "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (literal a)
    [literal b, equivalent a b, literal a] true = false := by decide

example : sourceOk "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (literal a)
    [literal b, pequal (iffTerm a b) (.quote .nil)] true = false := by decide

example : sourceOk "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (literal a)
    [literal b, equivalent a b] false = false := by decide

example : sourceOk "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (por p (literal a))
    [por p (literal b), por q (equivalent a b)] true = false := by decide

example : sourceOk "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR" (por (literal a) p)
    [por p (literal b), pequal a b] true = false := by decide

example : sourceOk "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR" (por (literal a) (por p q))
    [por p (por (literal b) q), equivalent a b] true = false := by decide

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms ++ [por p (por (literal b) q), equivalent a b]
  theorems := Wrapper.requiredTheorems

private theorem firstDerives : Level1.Derives seed (por p (por (literal b) q)) :=
  Level1.level_contract (input := .node .axiom (por p (por (literal b) q)) [] .none)
    (show Level1.level.check seed _ = some (por p (por (literal b) q)) by decide)

private theorem rowDerives : Level1.Derives seed (equivalent a b) :=
  Level1.level_contract (input := .node .axiom (equivalent a b) [] .none)
    (show Level1.level.check seed _ = some (equivalent a b) by decide)

example : ∃ appeal, Level1.level.Accepts seed appeal (por (por (literal a) p) q) := by
  apply witness (method := "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR")
    (premises := [por p (por (literal b) q), equivalent a b]) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)
  intro f mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact firstDerives
  · exact (List.mem_singleton.mp h).symm ▸ rowDerives

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.IffLiteral.Tests

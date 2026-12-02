module

import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.FormulaFromClause.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.FormulaFromClause.Tests

open AuxSplit (ifTerm literal notTerm)
open Formula (pequal por pnot)

private def x : Term := .lambda ["V"] (.var "V") (.cons (.var "X") .nil)
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth
private def eqCall (a b : Term) : Term := .call "EQUAL" (.cons a (.cons b .nil))
private def tag : String := "CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE"
private def f : Formula := por (pnot (pequal x y)) (por (pequal y z) (pnot (pnot (pequal z x))))
private def compiled : Term :=
  ifTerm ⟨ifTerm ⟨eqCall x y, qnil, qt⟩, qt,
    ifTerm ⟨eqCall y z, qt, ifTerm ⟨ifTerm ⟨eqCall z x, qnil, qt⟩, qnil, qt⟩⟩⟩
private def child : Formula := literal compiled

example : compileFormula f = compiled := by decide
example : sourceOk tag f [child] true = true := by decide
example : sourceOk tag f [] true = false := by decide
example : sourceOk tag f [child, child] true = false := by decide
example : sourceOk tag f [pequal compiled qt] true = false := by decide
example : sourceOk tag f [child] false = false := by decide
example : sourceOk "OTHER" f [child] true = false := by decide
example : sourceOk tag (pnot (pequal x y)) [literal (notTerm (eqCall x y))] true = false := by
  decide

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Wrapper.requiredAxioms ++ [child]
  theorems := Wrapper.requiredTheorems

private theorem childDerives : Level1.Derives seed child :=
  Level1.level_contract (input := .node .axiom child [] .none) (by rfl)

example : ∃ appeal, Level1.level.Accepts seed appeal f :=
  witness (method := tag) (premises := [child]) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)
    (fun _ h => (List.mem_singleton.mp h).symm ▸ childDerives)

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.FormulaFromClause.Tests

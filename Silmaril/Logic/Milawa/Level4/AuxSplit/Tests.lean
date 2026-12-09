module

import Silmaril.Logic.Milawa.Level4.AuxSplit.Thms

namespace Silmaril.Milawa.Level4.AuxSplit.Tests

open Formula (por)

private def x : Term := .var "TEST"
private def y : Term := .call "F" (.cons x .nil)
private def z : Term := .quote (.nat 0)
private def n (a : Term) : Term := .call "NOT" (Arguments.ofList [a])
private def lit (a : Term) : Formula := .pnot (.pequal a (.quote (.symbol "NIL")))
private def condTerm : Term := .call "IF" (Arguments.ofList [x, y, z])
private def p : Formula := .pequal y z

private def thenPositive := por (lit (n x)) (lit y)
private def elsePositive := por (lit x) (lit z)
private def thenNegative := por (lit (n x)) (lit (n y))
private def elseNegative := por (lit x) (lit (n z))

private def ctx (premises : List Formula) : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
    axioms := premises ++ Wrapper.requiredAxioms
    theorems := Wrapper.requiredTheorems }

private theorem checksWitness (method : String) (claim : Formula) (premises : List Formula)
    (accepted : sourceOk method claim premises true = true)
    (wrapper : Wrapper.check (ctx premises) = true)
    (wf : premises.all (·.wellFormed (ctx premises).hasArity) = true)
    (syn : premises.all Formula.syntaxOk = true) :
    ∃ appeal, Level1.level.Accepts (ctx premises) appeal claim := by
  apply witness wrapper accepted
  intro f mem
  have ax : f ∈ (ctx premises).axioms := List.mem_append_left _ mem
  have h := List.all_eq_true.mp wf f mem
  have hs := List.all_eq_true.mp syn f mem
  exact .step (method := .axiom) (premises := []) (extras := .none)
    (by simp [Level1.step, ax, h, hs]) (by simp)

example : ∃ a, Level1.level.Accepts (ctx [thenPositive, elsePositive]) a (lit condTerm) :=
  checksWitness "CLAUSE.AUX-SPLIT-POSITIVE-BLDR" _ _ (by decide) (by decide) (by decide) (by decide)

example : ∃ a, Level1.level.Accepts (ctx [por thenPositive p, por elsePositive p]) a
    (por (lit condTerm) p) :=
  checksWitness "CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR" _ _ (by decide) (by decide) (by decide) (by decide)

example : ∃ a, Level1.level.Accepts (ctx [thenNegative, elseNegative]) a (lit (n condTerm)) :=
  checksWitness "CLAUSE.AUX-SPLIT-NEGATIVE-BLDR" _ _ (by decide) (by decide) (by decide) (by decide)

example : ∃ a, Level1.level.Accepts (ctx [por p thenNegative, por p elseNegative]) a
    (por p (lit (n condTerm))) :=
  checksWitness "CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR" _ _
    (by decide) (by decide) (by decide) (by decide)

example : sourceOk "CLAUSE.AUX-SPLIT-POSITIVE-BLDR" (lit condTerm)
    [thenPositive, elsePositive] false = false := by decide
example : sourceOk "CLAUSE.AUX-SPLIT-POSITIVE-BLDR" (lit condTerm)
    [elsePositive, thenPositive] true = false := by decide
example : sourceOk "CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR" (por p (lit condTerm))
    [por thenPositive p, por elsePositive p] true = false := by decide
example : sourceOk "CLAUSE.AUX-SPLIT-NEGATIVE-BLDR" (lit (n condTerm))
    [thenPositive, elsePositive] true = false := by decide
example : sourceOk "CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR" (por p (lit (n condTerm)))
    [por p thenNegative, por (lit x) elseNegative] true = false := by decide

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.AuxSplit.Tests

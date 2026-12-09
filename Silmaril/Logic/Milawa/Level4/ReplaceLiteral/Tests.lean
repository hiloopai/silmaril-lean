module

import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Thms

namespace Silmaril.Milawa.Level4.ReplaceLiteral.Tests

open Formula (pequal pnot por)

private def a : Term := .var "A"
private def b : Term := .call "F" (.cons a .nil)
private def lit (t : Term) : Formula := pnot (pequal t (.quote (.symbol "NIL")))
private def p : Formula := pequal a a
private def q : Formula := pequal b b

private def lastPremises := [por p (lit b), pequal a b]
private def lastClaim := por (lit a) p
private def middlePremises := [por p (por (lit b) q), pequal a b]
private def middleClaim := por (por (lit a) p) q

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

example : ∃ w, Level1.level.Accepts (ctx lastPremises) w lastClaim :=
  checksWitness "CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR" _ _ (by decide) (by decide) (by decide) (by decide)
example : ∃ w, Level1.level.Accepts (ctx lastPremises) w lastClaim :=
  checksWitness "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR" _ _
    (by decide) (by decide) (by decide) (by decide)
example : ∃ w, Level1.level.Accepts (ctx middlePremises) w middleClaim :=
  checksWitness "CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR" _ _
    (by decide) (by decide) (by decide) (by decide)
example : ∃ w, Level1.level.Accepts (ctx middlePremises) w middleClaim :=
  checksWitness "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR" _ _
    (by decide) (by decide) (by decide) (by decide)

example : sourceOk "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR" middleClaim middlePremises true =
    false := by decide
example : sourceOk "CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR" lastClaim lastPremises false =
    false := by decide
example : sourceOk "CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR" lastClaim lastPremises.reverse true =
    false := by decide
example : sourceOk "CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR" middleClaim
    [por p (por (lit b) q), pequal b a] true = false := by decide

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.ReplaceLiteral.Tests

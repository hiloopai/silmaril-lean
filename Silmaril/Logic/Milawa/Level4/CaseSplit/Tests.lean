module

import Silmaril.Logic.Milawa.Level4.CaseSplit.Thms
import Silmaril.Logic.Milawa.Level1.Thms

namespace Silmaril.Milawa.Level4.CaseSplit.Tests

open Formula (pequal pnot por)

private def x : Term := .var "TEST"
private def a : Term := .var "VALUE"
private def y : Term := .call "F" (.cons a .nil)
private def z : Term := .quote (.nat 0)
private def nilTerm : Term := .quote .nil
private def thenPremise := por (pequal x nilTerm) (pequal a y)
private def elsePremise := por (pnot (pequal x nilTerm)) (pequal a z)
private def claim := pequal a (.call "IF" (.cons x (.cons y (.cons z .nil))))
private def p := pequal z z
private def q := pequal x x
private def children := [thenPremise, elsePremise]
private def disjoinedChildren := [por p thenPremise, por p elsePremise]

example : sourceOk plainName claim children true = true := by decide
example : sourceOk disjoinedName (por p claim) disjoinedChildren true = true := by decide
example : sourceOk plainName claim children false = false := by decide
example : sourceOk plainName claim children.reverse true = false := by decide
example : sourceOk plainName claim (children ++ [thenPremise]) true = false := by decide
example : sourceOk "CLAUSE.CASES-LEMMA" claim children true = false := by decide
example : sourceOk plainName (por p claim) disjoinedChildren true = false := by decide
example : sourceOk disjoinedName (por p claim) [por p thenPremise, por q elsePremise] true =
    false := by decide
example : sourceOk plainName (pequal a (.call "IF" (.cons x (.cons z (.cons y .nil)))))
    children true = false := by decide

private def ctx : Context :=
  { arities := [("IF", 3), ("F", 1), ("NOT", 1), ("EQUAL", 2), ("IFF", 2)]
    axioms := children ++ disjoinedChildren ++ Wrapper.requiredAxioms
    theorems := Wrapper.requiredTheorems }

private theorem ctxObligations : Obligations ctx :=
  ((Wrapper.check_iff ctx).mp (by decide)).caseSplit

private theorem childDerives (child : Formula) (member : child ∈ ctx.axioms)
    (wf : child.wellFormed ctx.hasArity = true) (syn : child.syntaxOk = true) :
    Level1.Derives ctx child :=
  .step (method := .axiom) (premises := []) (extras := .none)
    (by simp [Level1.step, wf, syn, member]) (by simp)

example : ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  witness (method := plainName) (premises := children) (extrasNil := true) ctxObligations
    (by decide) (by
      intro f member
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact childDerives _ (by decide) (by decide) (by decide))

example : ∃ appeal, Level1.level.Accepts ctx appeal (por p claim) :=
  witness (method := disjoinedName) (premises := disjoinedChildren) (extrasNil := true)
    ctxObligations (by decide) (by
      intro f member
      simp only [disjoinedChildren, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact childDerives _ (by decide) (by decide) (by decide))

private def theoremInWrongTable : Context :=
  { ctx with axioms := casesTheorem :: ctx.axioms, theorems := [] }

example : ¬ Obligations theoremInWrongTable := by simp [Obligations, theoremInWrongTable]

private def withoutIf : Context := { ctx with arities := [("F", 1)] }

example : ¬ Obligations withoutIf := by
  unfold Obligations
  decide

#print axioms sourceOk_iff
#print axioms derives
#print axioms derives_from_wrapper
#print axioms witness

end Silmaril.Milawa.Level4.CaseSplit.Tests

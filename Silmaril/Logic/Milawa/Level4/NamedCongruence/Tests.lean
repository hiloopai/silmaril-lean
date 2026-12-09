module

import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.NamedCongruence.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms

namespace Silmaril.Milawa.Level4.NamedCongruence.Tests

open Formula (pequal por pnot)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def lam (actual : Term) : Term := .lambda ["V"] (.var "V") (.cons actual .nil)
private def fCall (a b : Term) : Term := .call "F" (.cons a (.cons b .nil))
private def plain : String := "BUILD.EQUAL-BY-ARGS"
private def disjoined : String := "BUILD.DISJOINED-EQUAL-BY-ARGS"
private def claim : Formula := equalFormula (fCall (lam x) y) (fCall (lam y) z)
private def p : Formula := pnot (pequal z (.quote .nil))
private def premises : List Formula := [equalFormula (lam x) (lam y), equalFormula y z]

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 2), ("G", 2), ("ZERO", 0)]
  axioms := Wrapper.requiredAxioms ++ premises
  theorems := Wrapper.requiredTheorems

example : sourceOk seed plain claim premises true = true := by decide
example : sourceOk seed disjoined (por p claim) (premises.map (por p)) true = true := by decide
example : sourceOk seed plain claim [] true = false := by decide
example : sourceOk seed plain claim (premises ++ premises) true = false := by decide
example : sourceOk seed plain claim premises.reverse true = false := by decide
example : sourceOk seed plain claim [equalFormula (lam y) (lam x), equalFormula y z] true =
    false := by decide
example : sourceOk seed plain claim [pequal (lam x) (lam y), equalFormula y z] true = false := by
  decide

example : sourceOk seed plain
    (equalFormula (fCall (lam x) y) (.call "G" (.cons (lam y) (.cons z .nil)))) premises true =
    false := by decide

example : sourceOk seed plain (equalFormula (lam x) (lam y)) [equalFormula x y] true = false := by
  decide

example : sourceOk seed disjoined (por p claim)
    [por p (equalFormula (lam x) (lam y)), por (pnot p) (equalFormula y z)] true = false := by decide

example : sourceOk { seed with arities := ("F", 1) :: seed.arities } plain claim premises true =
    false := by decide

example : sourceOk seed disjoined (por (pequal (.call "MISSING" .nil) x) claim)
    (premises.map (por (pequal (.call "MISSING" .nil) x))) true = false := by decide

example : sourceOk seed plain claim premises false = false := by decide

private def nullary : Formula := equalFormula (.call "ZERO" .nil) (.call "ZERO" .nil)

example : sourceOk seed plain nullary [] true = true := by decide
example : sourceOk seed disjoined (por p nullary) [] true = true := by decide

example : ∃ appeal, Level1.level.Accepts seed appeal (por p nullary) :=
  witness (method := disjoined) (premises := []) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide) (by simp)

example : ∃ appeal, Level1.level.Accepts seed appeal claim := by
  apply witness (method := plain) (premises := premises) (extrasNil := true)
    ((Wrapper.check_iff seed).mp (by decide)) (by decide)
  intro f hf
  simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact Level1.level_contract (input := .node .axiom (equalFormula (lam x) (lam y)) [] .none)
      (by rfl)
  · exact Level1.level_contract (input := .node .axiom (equalFormula y z) [] .none) (by rfl)

#print axioms sourceOk_iff
#print axioms derives
#print axioms witness

end Silmaril.Milawa.Level4.NamedCongruence.Tests

module

import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import Silmaril.Logic.Milawa.Level6.Thms
-- Evaluate the predecessor recipe table in the fixture.
import all Silmaril.Logic.Milawa.Level2.Rules.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Builders
open Silmaril.Milawa.ClauseRules

namespace Silmaril.Milawa.ClauseRules.Level7.MixedTests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def hyp : Term := notTerm nilTerm

private def clause (first second : Term) : Formula := .por (literal first) (literal second)

private def leftEq : Formula := .pequal y hyp
private def rightEq : Formula := .pequal z x
private def ctx : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
  axioms := Level6.Source.axiomGates ++ [leftEq, rightEq]
  theorems := Level6.Source.theoremGates

private def contradiction : Level5.Extras :=
  .eqtrace (.node "NEGATIVE-IFF" .iff nilTerm (.quote .truth) [] true) ⟨[x], [hyp]⟩

private def axiomLeaf (claim : Formula) : Level6.Appeal := .node .axiom claim [] (.inherited .none)

-- A Level 6 split below an inherited Level 4 cutoff still uses Level 6.
private def mixedSix (properTodo : Bool) (traceExtras : Level5.Extras) : Level6.Appeal :=
  let leaf : Level6.Appeal :=
    .node (.ofName "RW.EQTRACE-CONTRADICTION-BLDR") (clause x hyp) [] (.inherited traceExtras)
  let split : Level6.Appeal :=
    .node (.ofName "CLAUSE.SIMPLE-SPLIT-BLDR") (clause hyp x) [leaf] (.simpleSplit [hyp, x])
  let cutoff : Level6.Appeal :=
    .node (.ofName Level4.LimsplitCutoff.methodName) (clause x hyp) [split]
      (.inherited (.inherited (.limsplitCutoff ⟨[x], [hyp], properTodo⟩)))
  let subset : Level6.Appeal :=
    .node (.ofName "BUILD.GENERIC-SUBSET") (clause hyp x) [cutoff]
      (.inherited (.inherited (.inherited
        (.subset [literal x, literal hyp] [literal hyp, literal x]))))
  let update : Level6.Appeal :=
    .node (.ofName "CLAUSE.UPDATE-CLAUSE-BLDR") (clause y z)
      [subset, axiomLeaf leftEq, axiomLeaf rightEq] (.inherited .none)
  .node (.ofName "BUILD.COMMUTE-OR") (clause z y) [update] (.inherited .none)

mutual
  private def embed : Level6.Appeal → Appeal
    | .node method claim children extras => .node method claim (embedForest children) (.inherited extras)
  private def embedForest : List Level6.Appeal → List Appeal
    | [] => []
    | a :: rest => embed a :: embedForest rest
end

-- The inherited primitive root checks its Level 7 child at the active level.
private def mixedSeven (properTodo : Bool) (traceExtras : Level5.Extras) : Appeal :=
  let split : Appeal :=
    .node (.ofName "CLAUSE.SPLIT-BLDR") (clause y z) [embed (mixedSix properTodo traceExtras)]
      (.split ⟨false, 0, 0, [y, z]⟩)
  .node .expansion (.por (literal x) (clause y z)) [split] (.inherited (.inherited .none))

example : Level6.level.check ctx (mixedSix true contradiction) = some (clause z y) :=
  by decide +kernel

example : ∃ witness, Level1.level.Accepts ctx witness (clause z y) :=
  Level6.checked_witness (appeal := mixedSix true contradiction) (by
    change Level6.level.check ctx (mixedSix true contradiction) = some (clause z y)
    decide +kernel)

example : ∃ witness, Level1.level.Accepts ctx witness (.por (literal x) (clause y z)) :=
  checked_witness (appeal := mixedSeven true contradiction) (by
    change level.check ctx (mixedSeven true contradiction) = some (.por (literal x) (clause y z))
    decide +kernel)

example : level.check ctx (mixedSeven false contradiction) = none := by decide +kernel
example : level.check ctx (mixedSeven true .none) = none := by decide +kernel

example : Level6.level.check ctx (mixedSix false contradiction) = none := by decide +kernel

example : checkTree {ctx with theorems := []} (mixedSeven true contradiction) = true ∧
    level.check {ctx with theorems := []} (mixedSeven true contradiction) = none :=
  by decide +kernel

private def traceRule : Level4.RewriteTrace.Rule :=
  {name := "RULE", kind := "REWRITE", hypotheses := [], equiv := "IFF", lhs := x, rhs := .quote .truth}
private def traceExtras : Level4.RewriteTrace.Extras := ⟨none, traceRule, [("X", y)]⟩

private def traceLeaf : Appeal :=
  .node (.ofName Level4.RewriteTrace.Mode.plain.tag) traceExtras.goal []
    (.inherited (.inherited (.inherited (.rewriteTrace traceExtras))))

example : proofp {ctx with theorems := traceRule.formula :: ctx.theorems} traceLeaf = true :=
  by decide +kernel

example : proofp ctx traceLeaf = false := by decide +kernel

end Silmaril.Milawa.ClauseRules.Level7.MixedTests

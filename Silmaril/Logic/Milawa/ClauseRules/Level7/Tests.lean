module

import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import Silmaril.Logic.Milawa.Level2.Thms
-- The fixture evaluates the landed Level 2 recipe table.
import all Silmaril.Logic.Milawa.Level2.Rules.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Builders
open Silmaril.Milawa.ClauseRules

namespace Silmaril.Milawa.ClauseRules.Level7.Tests

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def f (t : Term) : Term := .call "F" (.cons t .nil)

private def ctx (extra : List Formula := []) : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
  axioms := Level6.Source.axiomGates
  theorems := Level6.Source.theoremGates ++ extra

private def splitMethod : Level1.Method := .ofName "CLAUSE.SPLIT-BLDR"

private def closedClaim : Formula := .por (literal a) (literal (notTerm a))
private def closedSplit : Appeal :=
  .node splitMethod closedClaim [] (.split ⟨false, 0, 0, [a, notTerm a]⟩)

example : Source.splitAxiomGates.length = 5 ∧ Source.splitTheoremGates.length = 20 :=
  by decide +kernel

example : proofp (ctx []) closedSplit = true := by decide +kernel

example : level.check (ctx []) closedSplit = some closedClaim :=
  by decide +kernel

example : Level6.SourceContext (ctx []) :=
  ((checkContext_iff _).1 (by decide +kernel)).toLevel6

-- Removing any required member leaves the auxiliary tree accepted and
-- causes the outer proof checker to reject it.
example : Level6.Source.axiomGates.all (fun formula =>
    let missing := { ctx [] with axioms := Level6.Source.axiomGates.erase formula }
    checkTree missing closedSplit && !proofp missing closedSplit) = true :=
  by decide +kernel

example : Level6.Source.theoremGates.all (fun formula =>
    let missing := { ctx [] with theorems := Level6.Source.theoremGates.erase formula }
    checkTree missing closedSplit && !proofp missing closedSplit) = true :=
  by decide +kernel

example : ["NOT", "EQUAL", "IFF", "IF"].all (fun name =>
    !proofp { ctx [] with arities := (name, 0) :: (ctx []).arities } closedSplit) =
      true := by decide +kernel

example : proofp { ctx [] with arities := (ctx []).arities ++ [("IF", 0)] } closedSplit =
    true := by decide +kernel

-- A Level 2 root consumes a Level 7 child under the active dispatcher.
private def swappedClaim : Formula := .por (literal (notTerm a)) (literal a)
private def inheritedRoot : Appeal :=
  .node (.ofName "BUILD.COMMUTE-OR") swappedClaim [closedSplit] (.inherited (.inherited .none))

example : ∃ witness, Level1.level.Accepts (ctx []) witness swappedClaim :=
  checked_witness (appeal := inheritedRoot) (by
    change level.check (ctx []) inheritedRoot = some swappedClaim
    decide +kernel)

private def left : Formula := .por (literal (f b)) (literal (notTerm a))
private def right : Formula := .por (literal (f c)) (literal a)
private def input : Term := f (ifTerm a b c)
private def goal : Formula := literal input

private def entry (claim : Formula) : Appeal :=
  .node .theorem claim [] (.inherited (.inherited .none))

private def liftedSplit (children : List Appeal) : Appeal :=
  .node splitMethod goal children (.split ⟨true, 0, 0, [input]⟩)

example : ∃ witness, Level1.level.Accepts (ctx [left, right]) witness goal :=
  checked_witness (appeal := liftedSplit [entry left, entry right]) (by
    change level.check (ctx [left, right]) (liftedSplit [entry left, entry right]) = some goal
    decide +kernel)

example : proofp (ctx [left, right]) (liftedSplit [entry right, entry left]) = false :=
  by decide +kernel

example : proofp (ctx [left]) (liftedSplit [entry left, entry right]) = false :=
  by decide +kernel

example : checkForest (ctx []) [] = true := by decide +kernel

example : ∀ claim ∈ [closedSplit, inheritedRoot].map Appeal.claim, Level1.Derives (ctx []) claim :=
  check_forest_derives
    ((checkContext_iff _).1 (by decide +kernel)) (by decide +kernel)

example : checkForest (ctx []) [closedSplit, entry (literal a)] = false := by decide +kernel

private def factorInput : Term := ifTerm a b c
private def factorClaim : Formula := .por (.pequal a nilTerm) (.pequal factorInput b)
private def inheritedFactor : Appeal :=
  .node (.ofName "CLAUSE.FACTOR-BLDR") factorClaim []
    (.inherited (.factor ⟨factorInput, [(a, true)]⟩))

example : ∃ witness, Level1.level.Accepts (ctx []) witness factorClaim :=
  checked_witness (appeal := inheritedFactor) (by
    change level.check (ctx []) inheritedFactor = some factorClaim
    decide +kernel)

example : proofp (ctx [])
    (.node splitMethod closedClaim [] (.inherited (.inherited .none))) = false := by decide +kernel

#print axioms Source.splitAxiomGates_subset
#print axioms Source.splitTheoremGates_subset
#print axioms SourceContext.toLevel6
#print axioms SourceContext.toLevel5
#print axioms checkContext_iff_level6
#print axioms checkContext_iff
#print axioms proofp_iff
#print axioms accepts_iff
#print axioms check_tree_derives
#print axioms check_forest_derives
#print axioms level_contract
#print axioms step_inherited
#print axioms checked_witness
#print axioms check_sound

end Silmaril.Milawa.ClauseRules.Level7.Tests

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

private def prior : Level6.PriorStep Level1.Extras := Level2.step

private theorem priorSound : prior.Sound := by
  intro context method claim premises extras _ accepted derived
  exact Level2.step_derives accepted derived

private def splitMethod : Level1.Method := .ofName "CLAUSE.SPLIT-BLDR"

private def closedClaim : Formula := .por (literal a) (literal (notTerm a))
private def closedSplit : Appeal Level1.Extras :=
  .node splitMethod closedClaim [] (.split ⟨false, 0, 0, [a, notTerm a]⟩)

example : Source.splitAxiomGates.length = 5 ∧ Source.splitTheoremGates.length = 20 :=
  by decide +kernel

example : proofp prior (ctx []) closedSplit = true := by decide +kernel

example : (level prior).check (ctx []) closedSplit = some closedClaim :=
  by decide +kernel

example : Level6.SourceContext (ctx []) :=
  ((checkContext_iff _).1 (by decide +kernel)).toLevel6

-- Removing any required member leaves the auxiliary tree accepted and
-- causes the outer proof checker to reject it.
example : Level6.Source.axiomGates.all (fun formula =>
    let missing := { ctx [] with axioms := Level6.Source.axiomGates.erase formula }
    checkTree prior missing closedSplit && !proofp prior missing closedSplit) = true :=
  by decide +kernel

example : Level6.Source.theoremGates.all (fun formula =>
    let missing := { ctx [] with theorems := Level6.Source.theoremGates.erase formula }
    checkTree prior missing closedSplit && !proofp prior missing closedSplit) = true :=
  by decide +kernel

example : ["NOT", "EQUAL", "IFF", "IF"].all (fun name =>
    !proofp prior { ctx [] with arities := (name, 0) :: (ctx []).arities } closedSplit) =
      true := by decide +kernel

example : proofp prior { ctx [] with arities := (ctx []).arities ++ [("IF", 0)] } closedSplit =
    true := by decide +kernel

-- A Level 2 root consumes a Level 7 child under the active dispatcher.
private def swappedClaim : Formula := .por (literal (notTerm a)) (literal a)
private def inheritedRoot : Appeal Level1.Extras :=
  .node (.ofName "BUILD.COMMUTE-OR") swappedClaim [closedSplit] (.inherited (.inherited .none))

example : ∃ witness, Level1.level.Accepts (ctx []) witness swappedClaim :=
  checked_witness priorSound (appeal := inheritedRoot) (by
    change (level prior).check (ctx []) inheritedRoot = some swappedClaim
    decide +kernel)

private def left : Formula := .por (literal (f b)) (literal (notTerm a))
private def right : Formula := .por (literal (f c)) (literal a)
private def input : Term := f (ifTerm a b c)
private def goal : Formula := literal input

private def entry (claim : Formula) : Appeal Level1.Extras :=
  .node .theorem claim [] (.inherited (.inherited .none))

private def liftedSplit (children : List (Appeal Level1.Extras)) : Appeal Level1.Extras :=
  .node splitMethod goal children (.split ⟨true, 0, 0, [input]⟩)

example : ∃ witness, Level1.level.Accepts (ctx [left, right]) witness goal :=
  checked_witness priorSound (appeal := liftedSplit [entry left, entry right]) (by
    change (level prior).check (ctx [left, right]) (liftedSplit [entry left, entry right]) = some goal
    decide +kernel)

example : proofp prior (ctx [left, right]) (liftedSplit [entry right, entry left]) = false :=
  by decide +kernel

example : proofp prior (ctx [left]) (liftedSplit [entry left, entry right]) = false :=
  by decide +kernel

example : checkForest prior (ctx []) [] = true := by decide +kernel

example : ∀ claim ∈ [closedSplit, inheritedRoot].map Appeal.claim, Level1.Derives (ctx []) claim :=
  check_forest_derives (prior := prior) priorSound
    ((checkContext_iff _).1 (by decide +kernel)) (by decide +kernel)

example : checkForest prior (ctx []) [closedSplit, entry (literal a)] = false := by decide +kernel

private def factorInput : Term := ifTerm a b c
private def factorClaim : Formula := .por (.pequal a nilTerm) (.pequal factorInput b)
private def inheritedFactor : Appeal Level1.Extras :=
  .node (.ofName "CLAUSE.FACTOR-BLDR") factorClaim []
    (.inherited (.factor ⟨factorInput, [(a, true)]⟩))

example : ∃ witness, Level1.level.Accepts (ctx []) witness factorClaim :=
  checked_witness priorSound (appeal := inheritedFactor) (by
    change (level prior).check (ctx []) inheritedFactor = some factorClaim
    decide +kernel)

example : proofp (fun _ _ _ _ (_ : Unit) => true) (ctx [])
    (.node splitMethod closedClaim [] (.inherited (.inherited ()))) = false := by decide +kernel

#print axioms Source.splitAxiomGates_subset
#print axioms Source.splitTheoremGates_subset
#print axioms SourceContext.toLevel6
#print axioms checkContext_iff
#print axioms proofp_iff
#print axioms accepts_iff
#print axioms check_tree_derives
#print axioms check_forest_derives
#print axioms level_contract
#print axioms checked_witness

end Silmaril.Milawa.ClauseRules.Level7.Tests

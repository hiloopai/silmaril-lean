module

public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs

/-! One pass of source lifting and its termination measures. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRules.Level7

open Builders

mutual
  def simple : Term → Bool
    | .call "IF" (.cons _ (.cons _ (.cons _ .nil))) => false
    | .call _ args | .lambda _ _ args => simpleArgs args
    | _ => true

  def simpleArgs : Arguments → Bool
    | .nil => true
    | .cons a rest => simple a && simpleArgs rest
end

def lifted : Term → Bool
  | .call "IF" (.cons a (.cons b (.cons c .nil))) => lifted a && lifted b && lifted c
  | term => simple term

mutual
  /-- Source preorder includes repeated tests and descends through lambda actuals. -/
  def simpleTests : Term → List Term
    | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
      if simple a then a :: (simpleTests b ++ simpleTests c)
      else simpleTests a ++ simpleTests b ++ simpleTests c
    | .call _ args | .lambda _ _ args => simpleTestsArgs args
    | _ => []

  def simpleTestsArgs : Arguments → List Term
    | .nil => []
    | .cons a rest => simpleTests a ++ simpleTestsArgs rest
end

def caseSplit (term : Term) : List Term → Assignment → Term
  | [], assignment => factor assignment term
  | test :: rest, assignment =>
    let yes := caseSplit term rest ((test, true) :: assignment)
    let no := caseSplit term rest ((test, false) :: assignment)
    if yes = no then yes else ifTerm test yes no

/-- A bounded pass spends tests across an outer IF's test, true arm and false arm. -/
def liftStep (budget : Option Nat) : Term → Term × Option Nat
  | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
    let (nextA, afterA) := liftStep budget a
    let (nextB, afterB) := liftStep afterA b
    let (nextC, afterC) := liftStep afterB c
    (ifTerm nextA nextB nextC, afterC)
  | term =>
    if simple term then (term, budget) else
      let tests := simpleTests term
      let selected := budget.elim tests (fun k => tests.take k)
      (caseSplit term selected [], budget.map (· - tests.length))

/- Maximum conditional nesting along a term path. Lambda bodies are closed
code and lifting visits only the actual arguments. -/
mutual
  def ifDepth : Term → Nat
    | .call name args => argsDepth args + if name = "IF" ∧ args.length = 3 then 1 else 0
    | .lambda _ _ actuals => argsDepth actuals
    | _ => 0

  def argsDepth : Arguments → Nat
    | .nil => 0
    | .cons a rest => max (ifDepth a) (argsDepth rest)
end

/-- Once a conditional is at the top, its three children can each be lifted
independently. The rank counts only the remaining depth below other heads. -/
def unliftedRank : Term → Nat
  | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
    max (unliftedRank a) (max (unliftedRank b) (unliftedRank c))
  | term => ifDepth term

end Silmaril.Milawa.ClauseRules.Level7

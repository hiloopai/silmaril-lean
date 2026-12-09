module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! Ordered goal vectors shared by the standalone tactic compilers. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

abbrev Clause := List Term
abbrev Goals := List Clause

def literal (term : Term) : Formula := .pnot (.pequal term (.quote .nil))

def clauseFormula : Clause → Option Formula
  | [] => none
  | head :: tail => some (Level1.disjoin (literal head) (tail.map literal))

def goalFormulas (goals : Goals) : Option (List Formula) :=
  goals.mapM clauseFormula

def termAt (ctx : Context) (term : Term) : Bool :=
  term.wellFormed ctx.hasArity (fun _ => true)

def unary (name : String) (arg : Term) : Term :=
  .call name (.cons arg .nil)

/-- The exact ordered boundary between skeleton records. -/
def matchesGoals (goals : Goals) (proofs : List Level1.Appeal) : Bool :=
  goalFormulas goals == some (proofs.map Level1.Appeal.claim)

def goalsOk (ctx : Context) (goals : Goals) : Bool :=
  goals.all (fun clause => !clause.isEmpty && clause.all (termAt ctx))

/-- A vector of Level 1 appeals for the specified goals in one context. -/
structure GoalVector (ctx : Context) (goals : Goals) where
  proofs : List Level1.Appeal
  matchesGoals_eq : matchesGoals goals proofs = true
  checked : Level1.Appeal.checkForest ctx proofs = true

def GoalVector.check (ctx : Context) (goals : Goals) (proofs : List Level1.Appeal) :
    Option (GoalVector ctx goals) :=
  if matched : matchesGoals goals proofs = true then
    if valid : Level1.Appeal.checkForest ctx proofs = true then
      some ⟨proofs, matched, valid⟩
    else none
  else none

/-- A tactic's backwards transformation, after its source-specific checks. -/
abbrev BackwardStep (ctx : Context) (previous current : Goals) :=
  GoalVector ctx current → Option (GoalVector ctx previous)

end Silmaril.Milawa.Level11

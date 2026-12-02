module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Level7.Lift.Defs
public import Silmaril.Logic.Milawa.Level6.Defs
import Silmaril.Proofs.Logic.Milawa.Level7.LiftProgress

/-! The typed Level 7 split guard, dispatcher and proof wrapper. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRules.Level7

open Builders

/-- Every unbounded pass decreases the maximum unlifted conditional depth. -/
def liftUnlimited (term : Term) : Term :=
  if _done : lifted term = true then term
  else liftUnlimited (liftStep none term).1
termination_by unliftedRank term
decreasing_by exact Proofs.unlimitedDecrease term (Bool.eq_false_iff.2 _done)

/-- Every nonfinal bounded pass spends at least one selected test. -/
def liftLimited (budget : Nat) (term : Term) : Term :=
  if _spent : budget = 0 then term
  else if _done : lifted term = true then term
  else
    let next := liftStep (some budget) term
    liftLimited (next.2.getD 0) next.1
termination_by budget
decreasing_by
  exact Proofs.limitedDecrease term budget (Bool.eq_false_iff.2 _done) (Nat.pos_of_ne_zero _spent)

def liftTerm (budget : Option Nat) (term : Term) : Term :=
  match budget with
  | none => liftUnlimited term
  | some n => liftLimited n term

structure Extras where
  lift : Bool
  liftLimit : Nat
  splitLimit : Nat
  clause : List Term

def sourceLimit (limit : Nat) : Option Nat :=
  if limit = 0 then none else some limit

def liftClause (extras : Extras) : List Term :=
  if extras.lift then extras.clause.reverse.map (liftTerm (sourceLimit extras.liftLimit))
  else extras.clause

def residuals (extras : Extras) : List (List Term) :=
  cleanFrontier (splitFrontier (sourceLimit extras.splitLimit) (liftClause extras) [])

/-- The typed local guard computes ordered residuals before comparing
formulas. Recursive checks and witness construction belong to other layers. -/
def check (ctx : Context) (method : String) (claim : Formula)
    (children : List Formula) (extras : Option Extras) : Bool :=
  method == "CLAUSE.SPLIT-BLDR" && extras.any (fun e =>
    splitGuard ctx claim children e.clause (residuals e))

universe u

inductive StepExtras (Prior : Type u) where
  | inherited (value : Level6.Extras Prior)
  | split (value : Extras)
  | malformed

def step {Prior : Type u} (prior : Level6.PriorStep Prior) (ctx : Context)
    (method : Level1.Method) (claim : Formula) (children : List Formula)
    (extras : StepExtras Prior) : Bool :=
  match method with
  | .unsupported "CLAUSE.SPLIT-BLDR" =>
    match extras with
    | .split e => check ctx "CLAUSE.SPLIT-BLDR" claim children (some e)
    | _ => false
  | _ =>
    match extras with
    | .inherited e => Level6.step prior ctx method claim children e
    | _ => false

inductive Appeal (Prior : Type u) where
  | node (method : Level1.Method) (claim : Formula)
      (children : List (Appeal Prior)) (extras : StepExtras Prior)

def Appeal.claim {Prior : Type u} : Appeal Prior → Formula
  | .node _ claim _ _ => claim

mutual
  /-- The proof arm of the source auxiliary checker. Every child uses the
  active Level 7 dispatcher, including children of inherited methods. -/
  def checkTree {Prior : Type u} (prior : Level6.PriorStep Prior) (ctx : Context) :
      Appeal Prior → Bool
    | .node method claim children extras =>
      step prior ctx method claim (children.map Appeal.claim) extras &&
        checkForest prior ctx children

  /-- The list arm of the source auxiliary checker. -/
  def checkForest {Prior : Type u} (prior : Level6.PriorStep Prior) (ctx : Context) :
      List (Appeal Prior) → Bool
    | [] => true
    | proof :: proofs => checkTree prior ctx proof && checkForest prior ctx proofs
end

/-- The outer source proof wrapper checks the context before walking the tree. -/
def proofp {Prior : Type u} (prior : Level6.PriorStep Prior) (ctx : Context)
    (appeal : Appeal Prior) : Bool :=
  checkContext ctx && checkTree prior ctx appeal

def level {Prior : Type u} (prior : Level6.PriorStep Prior) : Level (Appeal Prior) where
  check ctx appeal := if proofp prior ctx appeal then some appeal.claim else none

end Silmaril.Milawa.ClauseRules.Level7

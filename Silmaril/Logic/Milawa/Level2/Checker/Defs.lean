module

public import Silmaril.Logic.Milawa.Level2.Rules.Defs

@[expose] public section

namespace Silmaril.Milawa.Level2

def ruleFor (tag : String) : Option Rule :=
  rules.find? (fun rule => rule.name == tag)

def nilExtras : Level1.Extras → Bool
  | .none => true
  | _ => false

/-- The 26 added clauses dispatch on the exact tag. Other methods use Level 1. -/
def step (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Level1.Extras) : Bool :=
  match method with
  | .unsupported name =>
    match ruleFor name with
    | none => false
    | some rule => claim.syntaxOk && rule.check ctx name claim premises (nilExtras extras)
  | _ => Level1.step ctx method claim premises extras

mutual
  def checkTree (ctx : Context) : Level1.Appeal → Bool
    | .node method claim children extras =>
      step ctx method claim (children.map Level1.Appeal.claim) extras && checkForest ctx children

  def checkForest (ctx : Context) : List Level1.Appeal → Bool
    | [] => true
    | proof :: proofs => checkTree ctx proof && checkForest ctx proofs
end

def level : Level Level1.Appeal where
  check ctx appeal := if checkTree ctx appeal then some appeal.claim else none

/-- Lower a single step after its input appeals have been lowered, in their original order. -/
def reduceStep (ctx : Context) (method : Level1.Method) (claim : Formula)
    (children : List Level1.Appeal) (extras : Level1.Extras) : Option Level1.Appeal :=
  let premises := children.map Level1.Appeal.claim
  match method with
  | .unsupported name => do
    if !claim.syntaxOk then none else
      let rule ← ruleFor name
      let env ← rule.matchStep ctx name claim premises (nilExtras extras)
      rule.recipe.expand env children
  | _ =>
    if Level1.step ctx method claim premises extras then
      some (.node method claim children extras)
    else none

mutual
  /-- Expand each added rule into checked Level 1 appeal shapes. -/
  def reduce (ctx : Context) : Level1.Appeal → Option Level1.Appeal
    | .node method claim children extras => do
      reduceStep ctx method claim (← reduceForest ctx children) extras

  def reduceForest (ctx : Context) : List Level1.Appeal → Option (List Level1.Appeal)
    | [] => some []
    | proof :: proofs => return (← reduce ctx proof) :: (← reduceForest ctx proofs)
end

end Silmaril.Milawa.Level2

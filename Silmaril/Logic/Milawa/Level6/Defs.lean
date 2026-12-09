module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.Level5.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs

/-! The typed Level 6 dispatcher and its active-level proof/list wrappers. -/

@[expose] public section

namespace Silmaril.Milawa.Level6

open ClauseRules

inductive Extras where
  | inherited (value : Level5.Extras)
  | simpleSplit (clause : List Term)
  | simpleLimsplit (value : LimitedExtras)
  | factor (value : FactorExtras)
  | malformed

inductive Appeal where
  | node (method : Level1.Method) (claim : Formula)
      (children : List Appeal) (extras : Extras)

def Appeal.claim : Appeal → Formula
  | .node _ claim _ _ => claim

/-- Delegate unmatched methods as one step, preserving the typed Level 5 extras. -/
def step (ctx : Context) (method : Level1.Method) (claim : Formula) (children : List Formula) (extras : Extras) :
    Bool :=
  match method with
  | .unsupported "CLAUSE.SIMPLE-SPLIT-BLDR" =>
    match extras with
    | .simpleSplit clause => simpleSplitCheck ctx "CLAUSE.SIMPLE-SPLIT-BLDR" claim children
        (some clause)
    | _ => false
  | .unsupported "CLAUSE.SIMPLE-LIMSPLIT-BLDR" =>
    match extras with
    | .simpleLimsplit e => simpleLimsplitCheck ctx "CLAUSE.SIMPLE-LIMSPLIT-BLDR" claim children
        (some e)
    | _ => false
  | .unsupported "CLAUSE.FACTOR-BLDR" =>
    match extras with
    | .factor e => factorCheck ctx "CLAUSE.FACTOR-BLDR" claim children (some e)
    | _ => false
  | _ =>
    match extras with
    | .inherited e => Level5.step ctx method claim children e
    | _ => false

mutual
  def checkTree (ctx : Context) :
      Appeal → Bool
    | .node method claim children extras =>
      step ctx method claim (children.map Appeal.claim) extras &&
        checkForest ctx children

  def checkForest (ctx : Context) :
      List Appeal → Bool
    | [] => true
    | proof :: proofs => checkTree ctx proof && checkForest ctx proofs
end

def proofp (ctx : Context) (appeal : Appeal) : Bool :=
  checkContext ctx && checkTree ctx appeal

def level : Level Appeal where
  check ctx appeal := if proofp ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level6

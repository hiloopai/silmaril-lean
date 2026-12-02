module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs

/-! The typed Level 6 dispatcher and proof/list wrappers. The predecessor's
extras and checker are supplied through its pending typed interface. -/

@[expose] public section

namespace Silmaril.Milawa.Level6

open ClauseRules

universe u

abbrev PriorStep (Input : Type u) :=
  Context → Level1.Method → Formula → List Formula → Input → Bool

inductive Extras (Prior : Type u) where
  | inherited (value : Prior)
  | simpleSplit (clause : List Term)
  | simpleLimsplit (value : LimitedExtras)
  | factor (value : FactorExtras)
  | malformed

inductive Appeal (Prior : Type u) where
  | node (method : Level1.Method) (claim : Formula)
      (children : List (Appeal Prior)) (extras : Extras Prior)

def Appeal.claim {Prior : Type u} : Appeal Prior → Formula
  | .node _ claim _ _ => claim

def step {Prior : Type u} (prior : PriorStep Prior) (ctx : Context)
    (method : Level1.Method) (claim : Formula) (children : List Formula) (extras : Extras Prior) :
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
    | .inherited e => prior ctx method claim children e
    | _ => false

mutual
  def checkTree {Prior : Type u} (prior : PriorStep Prior) (ctx : Context) :
      Appeal Prior → Bool
    | .node method claim children extras =>
      step prior ctx method claim (children.map Appeal.claim) extras &&
        checkForest prior ctx children

  def checkForest {Prior : Type u} (prior : PriorStep Prior) (ctx : Context) :
      List (Appeal Prior) → Bool
    | [] => true
    | proof :: proofs => checkTree prior ctx proof && checkForest prior ctx proofs
end

/-- The predicate is an integration contract for the inherited method. Local
Level 6 branches derive their conclusions from the exact context guard. -/
def PriorStep.Sound {Prior : Type u} (prior : PriorStep Prior) : Prop :=
  ∀ {ctx method claim children extras}, SourceContext ctx →
    prior ctx method claim children extras = true →
    (∀ f ∈ children, Level1.Derives ctx f) → Level1.Derives ctx claim

def level {Prior : Type u} (prior : PriorStep Prior) : Level (Appeal Prior) where
  check ctx appeal :=
    if checkContext ctx && checkTree prior ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level6

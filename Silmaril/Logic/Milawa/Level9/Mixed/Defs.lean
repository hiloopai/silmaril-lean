module

public import Silmaril.Logic.Milawa.Level9.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level9.Live.Defs
public import Silmaril.Logic.Milawa.Level8.Mixed.Defs

/-! Concrete Level 9 checking for the supported live world fragment. -/

@[expose] public section

namespace Silmaril.Milawa.Level9.Mixed

/-- World control uses the selected world's definitions in their original
order. All proof tables and arities come from the caller. The local guard
separately verifies the world list and selection. -/
def worldContext (ctx : Context) (worlds : List World) (index : Nat) : Context :=
  Level8.Mixed.localContext ctx (((World.find index worlds).map World.defs).getD [])

def urewriteGuard : Wrapper.LocalGuard :=
  fun worlds ctx goal claims e =>
    Live.claimsGuard (worldContext ctx worlds e.worldIndex) worlds e.worldIndex e.theoryName
      e.original e.result goal claims

abbrev Extras := Wrapper.StepExtras Level8.Trace (List Level8.CcStep)

def sourceStep (ctx : Context) (worlds : List World) (defs : List Definition)
    (method : Level1.Method) (claim : Formula) (children : List Formula) (extras : Extras) : Bool :=
  Wrapper.step (Level8.Mixed.localChecks ctx) urewriteGuard ctx worlds defs method claim children extras

/-- A tree polymorphic in its local extras. Level 10 uses the same tree
shape with its own extras and active one-step checker. -/
inductive Tree (Payload : Type) where
  | node (method : Level1.Method) (claim : Formula) (children : List (Tree Payload))
      (extras : Payload)

def Tree.claim {Payload : Type} : Tree Payload → Formula
  | .node _ claim _ _ => claim

mutual
  def Tree.appealp {Payload : Type} : Tree Payload → Bool
    | .node _ claim children _ => claim.syntaxOk && appealListp children

  def Tree.appealListp {Payload : Type} : List (Tree Payload) → Bool
    | [] => true
    | child :: rest => child.appealp && appealListp rest
end

mutual
  def Tree.checkTree {Payload : Type}
      (step : Level1.Method → Formula → List Formula → Payload → Bool) : Tree Payload → Bool
    | .node method claim children extras =>
      step method claim (children.map Tree.claim) extras && checkForest step children

  def Tree.checkForest {Payload : Type}
      (step : Level1.Method → Formula → List Formula → Payload → Bool) : List (Tree Payload) → Bool
    | [] => true
    | child :: rest => child.checkTree step && checkForest step rest
end

abbrev Core := Tree Extras
abbrev Appeal := Wrapper.Appeal Core

def checkTree (ctx : Context) (worlds : List World) (defs : List Definition) (core : Core) : Bool :=
  core.checkTree (sourceStep ctx worlds defs)

def coreChecks : Wrapper.CoreChecks Core := ⟨Tree.claim, Tree.appealp, checkTree⟩

def proofp (ctx : Context) (appeal : Appeal) : Bool :=
  Wrapper.proofp coreChecks ctx appeal

def level : Level Appeal where
  check ctx appeal := if proofp ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level9.Mixed

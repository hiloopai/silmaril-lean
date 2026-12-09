module

public import Silmaril.Logic.Milawa.Level11.Envelope.Defs
public import Silmaril.Logic.Milawa.Level11.Defs
public import Silmaril.Logic.Milawa.Level10.Mixed.Defs

/-! Cumulative Level 11 checking using the supported tactic history grammar. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Mixed

open Level9.Mixed (Tree)

inductive Extras where
  | inherited (extras : Level10.Mixed.Extras)
  | skeleton (history : Level11.Skeleton)
  | malformed

/-- The skeleton node checks source claims. Descendants are checked by
the active dispatcher even under an inherited node. -/
def sourceStep (ctx : Context) (worlds : List World) (defs : List Definition)
    (method : Level1.Method) (claim : Formula) (children : List Formula) (extras : Extras) : Bool :=
  if method = Envelope.localMethod then
    match extras with
    | .skeleton history => Level11.sourceAccepts ctx "TACTIC.COMPILE-SKELETON" history claim children worlds
    | _ => false
  else
    match extras with
    | .inherited extra => Level10.Mixed.sourceStep ctx worlds defs method claim children extra
    | _ => false

abbrev Core := Tree Extras
abbrev Appeal := Envelope.Appeal Core

def checkTree (ctx : Context) (worlds : List World) (defs : List Definition) (core : Core) : Bool :=
  core.checkTree (sourceStep ctx worlds defs)

def coreChecks : Envelope.CoreChecks Core := ⟨Tree.claim, Tree.appealp, checkTree⟩

def proofp (ctx : Context) (input : Appeal) : Bool :=
  Envelope.proofp coreChecks ctx input

def level : Level Appeal where
  check ctx input := if proofp ctx input then some input.claim else none

end Silmaril.Milawa.Level11.Mixed

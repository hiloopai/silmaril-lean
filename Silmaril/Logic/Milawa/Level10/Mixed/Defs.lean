module

public import Silmaril.Logic.Milawa.Level10.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level10.Live.Defs
public import Silmaril.Logic.Milawa.Level9.Mixed.Defs

/-! Concrete Level 10 checking for the supported live plan fragment. -/

@[expose] public section

namespace Silmaril.Milawa.Level10.Mixed

open Level9.Mixed (Tree worldContext urewriteGuard)

def crewriteGuard : Wrapper.LocalGuard Live.Plan :=
  fun worlds ctx goal claims e =>
    Live.claimsGuard (worldContext ctx worlds e.worldIndex) worlds e.worldIndex e.plan goal claims

abbrev Extras := Wrapper.StepExtras Level8.Trace (List Level8.CcStep) Live.Plan

def sourceStep (ctx : Context) (worlds : List World) (defs : List Definition)
    (method : Level1.Method) (claim : Formula) (children : List Formula) (extras : Extras) : Bool :=
  Wrapper.step (Level8.Mixed.localChecks ctx) urewriteGuard crewriteGuard ctx worlds defs method
    claim children extras

abbrev Core := Tree Extras
abbrev Appeal := Wrapper.Appeal Core

def checkTree (ctx : Context) (worlds : List World) (defs : List Definition) (core : Core) : Bool :=
  core.checkTree (sourceStep ctx worlds defs)

def coreChecks : Wrapper.CoreChecks Core := ⟨Tree.claim, Tree.appealp, checkTree⟩

def proofp (ctx : Context) (appeal : Appeal) : Bool :=
  Wrapper.proofp coreChecks ctx appeal

def level : Level Appeal where
  check ctx appeal := if proofp ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level10.Mixed

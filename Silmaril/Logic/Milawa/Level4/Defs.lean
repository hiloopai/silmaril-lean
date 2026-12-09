module

public import Silmaril.Logic.Milawa.Level3.Defs
public import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Defs
public import Silmaril.Logic.Milawa.Level4.RewriteTrace.Defs

@[expose] public section

namespace Silmaril.Milawa.Level4

/-- Local non-NIL extras have method-specific types. Inherited steps keep
the Level 3 representation. -/
inductive Extras where
  | inherited (extras : Level3.Extras)
  | limsplitCutoff (extras : LimsplitCutoff.Extras)
  | rewriteTrace (extras : RewriteTrace.Extras)

abbrev Extras.none : Extras := .inherited .none

def Extras.isNil : Extras → Bool
  | .inherited extras => extras.isNil
  | _ => false

def Extras.cutoff : Extras → Option LimsplitCutoff.Extras
  | .limsplitCutoff extras => some extras
  | _ => Option.none

def Extras.trace : Extras → Option RewriteTrace.Extras
  | .rewriteTrace extras => some extras
  | _ => Option.none

inductive Appeal where
  | node (method : Level1.Method) (claim : Formula) (children : List Appeal) (extras : Extras)

def Appeal.claim : Appeal → Formula
  | .node _ claim _ _ => claim

end Silmaril.Milawa.Level4

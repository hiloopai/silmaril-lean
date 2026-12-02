module

public import Silmaril.Logic.Milawa.Level2.Checker.Defs

/-! Typed appeals for the exported Milawa Level 3 checker. -/

@[expose] public section

namespace Silmaril.Milawa.Level3

/-- Extras are interpreted at the appeal's method. Predecessor methods use their
Level 1 representation. The two Level 3 list forms preserve order and repetition. -/
inductive Extras where
  | inherited (extras : Level1.Extras)
  | formulas (entries : List Formula)
  | subset (smaller larger : List Formula)
  deriving Repr

abbrev Extras.none : Extras := .inherited .none

def Extras.isNil : Extras → Bool
  | .inherited .none => true
  | _ => false

inductive Appeal where
  | node (method : Level1.Method) (claim : Formula) (children : List Appeal) (extras : Extras)
  deriving Repr

def Appeal.claim : Appeal → Formula
  | .node _ claim _ _ => claim

end Silmaril.Milawa.Level3

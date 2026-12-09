module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

open Standard Object Status

def visibleKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))

def nullTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩).get (by decide))

def unimplementedTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide))

def visible (segment state : Object) : Object := persistentRead visibleKey segment state

/-- The compatibility null-selector check exempts CS and SS. -/
def nullSelector (segment state : Object) : Bool :=
  decide (segment ≠ integer 1 ∧ segment ≠ integer 2) &&
    decide ((visible segment state).less (integer 4) ≠ nil)

/-- Select the supplied results at the two projected continuation sites. -/
def dispatch (mode segment state wide compatibility : Object) : Object :=
  if mode = integer 0 then wide
  else if mode = integer 1 then
    if nullSelector segment state then ofList [ofList [nullTag, segment], integer 0]
    else compatibility
  else ofList [ofList [unimplementedTag, mode], integer 0]

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

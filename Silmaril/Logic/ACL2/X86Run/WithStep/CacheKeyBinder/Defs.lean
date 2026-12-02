module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder

open Standard Object Status

/-- Encode the local R-W-X object as it appears in the certified key actual. -/
def accessCode (value : Object) : Object :=
  let read := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))
  let write := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide))
  let execute := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))
  if value.eql read = nil then
    if value.eql write = nil then
      if value.eql execute = nil then nil else integer 2
    else integer 1
  else integer 0

/-- The supplied objects follow the certified fast constructor's formal order.
The key binder encodes the seventh local value before passing it to the constructor. -/
def constructorArguments (args : Fin 9 → Object) : Fin 9 → Object :=
  ![args 0, args 1, args 2, args 3, args 4, args 5, accessCode (args 6), args 7, args 8]

def key (args : Fin 9 → Object) : Object :=
  TlbKey.construct (TlbKey.Fields.ofArguments (constructorArguments args))

/-- The local linear address, nine field values, state, and miss result are supplied. -/
def selectResult (linear : Object) (args : Fin 9 → Object) (state miss : Object) : Object :=
  CacheLookup.selectResult linear (key args) state miss

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder

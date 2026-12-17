module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary

open Standard Object Status

abbrev Binary := Object → Object → Object
abbrev Walk := (Fin 11 → Object) → Object

def pageDirectoryBase (cr3 : Object) : Object := fixedWidthProjection 64 40 12 cr3

def tableBase (cr3 : Object) : Object := (pageDirectoryBase cr3).ash (integer 12)

def finish (result : Object) : Object :=
  let flag := (integer 0).mvNth result
  let state := (integer 2).mvNth result
  if flag = nil then ofList [flag, (integer 1).mvNth result, state]
  else ofList [truth, integer 0, state]

/-- Start at the PML4 call boundary after the certified address and access fixes. -/
def walkWith (ctri : Binary) (walk : Walk) (linear access : Object) (args : Fin 10 → Object) : Object :=
  let base := tableBase (ctri (integer 3) (args 9))
  finish (walk ![linear, base, args 1, args 2, args 3, args 4, args 5, args 6, access, args 8, args 9])

/-- Supply logical MEMBER-EQUAL, CTRI, and the lower-level PML4 walk as functions.
The objects follow the ten original formals. -/
def dispatch (member ctri : Binary) (walk : Walk) (args : Fin 10 → Object) : Object :=
  let state := args 9
  if (appView state).logicalNot = nil then ofList [truth, integer 0, state]
  else
    let read := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))
    let write := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide))
    let execute := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))
    let access := args 7
    let normalized := if member access (ofList [read, write, execute]) = nil then read else access
    walkWith ctri walk (TranslationKeyInputs.fixAddress (args 0)) normalized args

end Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary

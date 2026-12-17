module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead

open Standard Object

abbrev Translate := Object → Object → Object → Object
abbrev ReadPhysical := Object → Object → Object

def noAddresses (state : Object) : Object := ofList [nil, nil, state]

/-- LAS-TO-PAS at length one, with IA32E-LA-TO-PA supplied at its original arguments. -/
def addressesAtOne (translate : Translate) (address access state : Object) : Object :=
  if AddIp.canonical address = nil then ofList [truth, nil, state]
  else
    let result := translate address access state
    let flag := (integer 0).mvNth result
    let physical := (integer 1).mvNth result
    let next := (integer 2).mvNth result
    ofList [flag, if flag = nil then ofList [physical] else nil, next]

/-- The system branch uses the state returned by address translation for both outcomes. -/
def finish (translation : Object) (readPhysical : ReadPhysical) : Object :=
  let flag := (integer 0).mvNth translation
  let addresses := (integer 1).mvNth translation
  let next := (integer 2).mvNth translation
  if flag = nil then ofList [nil, readPhysical addresses next, next]
  else ofList [flag, integer 0, next]

def systemAtOne (translate : Translate) (readPhysical : ReadPhysical)
    (address access state : Object) : Object :=
  finish (addressesAtOne translate address access state) readPhysical

end Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead

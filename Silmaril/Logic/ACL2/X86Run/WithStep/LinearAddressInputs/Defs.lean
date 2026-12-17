module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs

open Standard Object Status

abbrev Translate := Object → Object → Object → Object

/-- Logical MEMBER-EQUAL returns the first matching suffix. -/
def memberEqual (value : Object) : Object → Object
  | .cons head tail =>
    if value.equal head = nil then memberEqual value tail else .cons head tail
  | _ => nil

def readAccess : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))

def writeAccess : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide))

def executeAccess : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))

def accessKinds : Object := ofList [readAccess, writeAccess, executeAccess]

def normalizeAccess (access : Object) : Object :=
  if memberEqual access accessKinds = nil then readAccess else access

def normalizeAddress (address : Object) : Object :=
  Rip.logext (integer 48) (loghead (integer 48) address)

/-- The shared input prefix of the two paging wrappers.
The continuation starts after the source address and access bindings. -/
def translateWith (continuation : Translate) (address access state : Object) : Object :=
  if (appView state).logicalNot = nil then ofList [truth, integer 0, state]
  else continuation (normalizeAddress address) (normalizeAccess access) state

end Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs

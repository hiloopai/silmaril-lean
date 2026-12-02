module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead

open Standard Object Status

def rvmTag : Object :=
  .symbol ((Symbol.ofName? ⟨"X86ISA", "RVM08"⟩).get (by decide))

def rb1Tag : Object :=
  .symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide))

def n48 (address : Object) : Object := loghead (integer 48) address

/-- The total logical single-byte reader used in the application view. -/
def rvm (address state : Object) : Object :=
  if AddIp.canonical address = nil then ofList [rvmTag, integer 0, state]
  else ofList [nil, PeripheralClock.readByte (n48 address) state, state]

def emptyRead (state : Object) : Object := ofList [nil, integer 0, state]

/-- RB-1 at length one, with the base read's high byte contribution equal to zero. -/
def one (address state : Object) : Object :=
  if AddIp.canonical address = nil then ofList [rb1Tag, integer 0, state]
  else
    let byte := PeripheralClock.readByte (n48 address) state
    ofList [nil, byte.binaryLogior (integer 0), state]

/-- The projected RB body with the system-view result supplied explicitly. -/
def selectView (address state system : Object) : Object :=
  if appView state = nil then system else one address state

end Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead

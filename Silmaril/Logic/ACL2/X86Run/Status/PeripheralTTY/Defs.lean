module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY

open Standard Object

def inputKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))

def outputKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))

def input (state : Object) : Object := persistentRead inputKey nil state
def output (state : Object) : Object := persistentRead outputKey nil state

def bufferFix (value : Object) : Object :=
  if ttyBufferP value then value else nil

def setBuffer (key value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields)
    (.cons key nil) nil (bufferFix value) state

/-- ACL2 represents the two returned values by a proper two-element list. -/
def read (state : Object) : Object :=
  let buffer := input state
  if buffer = nil then .ofList [nil, state]
  else .ofList [buffer.car, setBuffer inputKey buffer.cdr state]

def write (byte state : Object) : Object :=
  setBuffer outputKey (.cons byte (output state)) state

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY

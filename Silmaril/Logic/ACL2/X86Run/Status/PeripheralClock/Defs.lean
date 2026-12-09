module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock

open Standard Object

def countKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))

def flagsKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))

def readCount (state : Object) : Object := persistentRead countKey nil state
def readFlags (state : Object) : Object := persistentRead flagsKey nil state
def readByte (index state : Object) : Object := persistentRead PeripheralWrite.memKey index state

def readFault (state : Object) : Object :=
  fault.read (recordPrimitives fieldRules Tlb.recordFields) state

def writeCount (value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields)
    (.cons countKey nil) (integer 0) value.nfix state

def writeFault (value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields)
    fault.key fault.fallback value state

def fixFlags (value : Object) : Object := loghead (integer 32) value

def interruptFlag (value : Object) : Object :=
  (fixFlags value).partSelectWidthLow (integer 1) (integer 9)

def interrupt : Object :=
  .ofList [.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), integer 32]

/-- The nested IFs in the pinned AND return the last ACL2 value. -/
def signal (elapsed state : Object) : Object :=
  if (integer 100000).less elapsed = nil then nil
  else if (interruptFlag (readFlags state)).equal (integer 1) = nil then nil
  else if (BooleanReaders.inhibitInterrupts state).logicalNot = nil then nil
  else if ((readByte (integer 264) state).equal (integer 0)).logicalNot = nil then nil
  else (readFault state).logicalNot

/-- The event branch reads FAULT from the state returned by the reset write. -/
def advance (state : Object) : Object :=
  let elapsed := readCount state
  if signal elapsed state = nil then writeCount ((integer 1).binaryAdd elapsed) state
  else
    let reset := writeCount (integer 0) state
    writeFault (.cons interrupt (readFault reset)) reset

/-- The outer view test precedes all updates in the prefix through the clock. -/
def phase (state : Object) : Object :=
  if appView state = nil then advance (PeripheralWrite.phase state) else state

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock

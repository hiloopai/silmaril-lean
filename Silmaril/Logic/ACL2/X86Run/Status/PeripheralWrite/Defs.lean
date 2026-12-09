module

public import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Defs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite

open Standard Object

def memKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))

def fixByte (value : Object) : Object := loghead (integer 8) value.ifix

/-- The persistent byte writer keeps the logical XW key's index unchanged. -/
def byte (index value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields)
    (.cons memKey index) (integer 0) (fixByte value) state

def write32 (address value state : Object) : Object :=
  if (appView state).logicalNot = nil then state
  else
    let addr := address.ifix
    let x0 := byte addr (value.partSelectWidthLow (integer 8) (integer 0)) state
    let x1 := byte ((integer 1).binaryAdd addr) (value.partSelectWidthLow (integer 8) (integer 8)) x0
    let x2 := byte ((integer 2).binaryAdd addr) (value.partSelectWidthLow (integer 8) (integer 16)) x1
    byte ((integer 3).binaryAdd addr) (value.partSelectWidthLow (integer 8) (integer 24)) x2

def write64 (address value state : Object) : Object :=
  if (appView state).logicalNot = nil then state
  else
    let addr := address.ifix
    let low := write32 addr (value.partSelectWidthLow (integer 32) (integer 0)) state
    write32 ((integer 4).binaryAdd addr) (value.partSelectWidthLow (integer 32) (integer 32)) low

/-- The projected peripheral prefix returns before the clock and TTY continuation. -/
def phase (state : Object) : Object :=
  if appView state = nil then
    let value := Timestamp.narrow ((integer 1).binaryAdd (Timestamp.read state))
    let updated := Timestamp.advance state
    if appView updated = nil then write64 (integer 256) value updated else updated
  else state

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite

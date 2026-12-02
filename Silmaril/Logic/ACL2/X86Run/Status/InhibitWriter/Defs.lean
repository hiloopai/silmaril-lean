module

public import Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter

open Standard

def writeName : Name := ⟨"X86ISA", "!INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩

/-- X86REC-SET takes the fixed value into SET1 and reattaches the original bad part. -/
def setRecord (p : RecordPrimitives) (key fallback fixed state : Object) : Object :=
  let record := toRecord p state
  let updated := setEntries p key fallback fixed record.car
  if updated = .nil then record.cdr else .cons updated record.cdr

def boolFix (value : Object) : Object := .ofBool (decide (value ≠ .nil))

def write (value state : Object) : Object :=
  setRecord (recordPrimitives fieldRules Tlb.recordFields)
    (.cons BooleanReaders.inhibitInterruptsKey .nil) .nil (boolFix value) state

end Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter

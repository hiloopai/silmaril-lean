module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbThms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status

open Standard

/-- The total persistent logical XR uses the default of the field in the key's CAR. -/
def persistentRead (field index state : Object) : Object :=
  readEntries (recordPrimitives fieldRules Tlb.recordFields) (.cons field index)
    (fieldRule fieldRules field).fallback
    (toRecord (recordPrimitives fieldRules Tlb.recordFields) state).car

def appViewName : Name := ⟨"X86ISA", "APP-VIEW"⟩

def appViewKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))

/-- The public logical APP-VIEW wrapper specializes persistent XR. -/
def appView (state : Object) : Object := persistentRead appViewKey .nil state

end Silmaril.Logic.ACL2.X86Run.Status

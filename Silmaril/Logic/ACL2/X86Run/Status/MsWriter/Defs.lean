module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.MsWriter

open Standard

def writeName : Name := ⟨"X86ISA", "!MS"⟩

/-- The sparse MS writer stores the value as supplied and deletes the NIL default. -/
def write (value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields) ms.key ms.fallback value state

end Silmaril.Logic.ACL2.X86Run.Status.MsWriter

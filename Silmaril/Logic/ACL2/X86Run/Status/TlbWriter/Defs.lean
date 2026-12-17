module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbWriter

open Standard Object

def fix (value : Object) : Object :=
  if Tlb.tlbP value then value else Tlb.layout.marker

/-- The persistent writer uses the TLB fix and the sparse record default. -/
def write (value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields)
    (.cons Tlb.layout.marker nil) Tlb.layout.marker (fix value) state

end Silmaril.Logic.ACL2.X86Run.Status.TlbWriter

module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4MarkingCalls

open Standard Object

/-- PML4 calls whose PAGE-PRESENT, ACCESSED-BIT and SET-ACCESSED-BIT are the pinned marking
projections. The entry-address, permission and PDPT calls stay supplied. -/
def calls (entryAddress : Object → Object → Object) (permission : Pml4EntryFields.Call 15)
    (pdpt : Pml4EntryFields.Call 14) : Pml4Walk.Calls :=
  ⟨entryAddress, Pml4Marking.present, Pml4Marking.accessed, Pml4Marking.setAccessed, permission, pdpt⟩

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4MarkingCalls

module

public import Silmaril.Logic.ACL2.Standard.BitUpdate.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking

open Standard Object Status

def present (entry : Object) : Object := Pml4EntryFields.field 1 0 entry

def accessed (entry : Object) : Object := Pml4EntryFields.field 1 5 entry

def setField (value entry : Object) : Object :=
  partInstallWidthLow (TlbKey.bitFix value) (Pml4EntryFields.fixEntry entry) (integer 1) (integer 5)

def setAccessed (entry : Object) : Object := setField (integer 1) entry

/-- The writer call in both PML4 marking arms. The surrounding branch supplies the state. -/
def write (address entry state : Object) : Object :=
  PeripheralWrite.write64 address (setAccessed entry) state

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking

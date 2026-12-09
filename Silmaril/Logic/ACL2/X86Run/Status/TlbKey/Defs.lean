module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbKey

open Standard Object

/-- Inputs in the certified constructor's order, before the logical field fixes. -/
structure Fields where
  wp : Object
  smep : Object
  smap : Object
  ac : Object
  nxe : Object
  implicitSupervisorAccess : Object
  access : Object
  cpl : Object
  vpn : Object

def bitFix (value : Object) : Object :=
  if value.eql (integer 1) = nil then integer 0 else integer 1

/-- Append each field at the low end after applying its ACL2 fix. -/
def construct (fields : Fields) : Object :=
  let bit := fun low high => Rip.logapp (integer 1) (bitFix low) high
  let twoBits := fun low high => Rip.logapp (integer 2) (loghead (integer 2) low) high
  let cpl := twoBits fields.cpl (loghead (integer 36) fields.vpn)
  let access := twoBits fields.access cpl
  let supervisor := bit fields.implicitSupervisorAccess access
  bit fields.wp (bit fields.smep (bit fields.smap (bit fields.ac (bit fields.nxe supervisor))))

end Silmaril.Logic.ACL2.X86Run.Status.TlbKey

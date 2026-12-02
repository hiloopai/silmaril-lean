module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

open Standard Object Status

/-- A single physical read followed by the fold's zero high-byte contribution. -/
def singletonValue (address state : Object) : Object :=
  (PeripheralClock.readByte address state).binaryLogior (integer 0)

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

module

public import Silmaril.Machine.MachineIR.Leaves.Defs
public import Silmaril.SSA.SimpleProfiles.Defs

/-! Common observation for SQLite's sequential scalar profiles. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Profiles

/-- Project storage, including cells the current thread cannot read. The
default outside backing memory is unobservable on the certified accesses.
This projection never supplies read, write or lifetime permissions. -/
def heap (m : Silmaril.Process.Memory) : Silmaril.SSA.SimpleProfiles.Heap :=
  fun i => UInt8.ofBitVec ((m.bytes.get? i).getD 0)

end Silmaril.Machine.MachineIR.Profiles

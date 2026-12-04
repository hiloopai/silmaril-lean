module
public import Silmaril.Machine.Memory.Agrees
public import Silmaril.Process.Memory
namespace Silmaril.Machine.Memory.ProcessTests
open Silmaril.Process

def snapshot (memory : Silmaril.Process.Memory) : Silmaril.Machine.Memory :=
  Silmaril.Machine.Memory.ofReader (fun a => (memory.bytes.get? a).map UInt8.ofBitVec)

private def memory : Silmaril.Process.Memory :=
  ⟨[⟨0, 2, ⟨true, true, false⟩⟩], Silmaril.Process.Memory.install ∅ 0 [0x41, 0x42]⟩

example : (snapshot memory).readByte? 0 = some 0x41 := by
  change (memory.bytes.get? 0).map UInt8.ofBitVec = some 0x41
  simp [memory, Silmaril.Process.Memory.install, Std.ExtHashMap.get?_eq_getElem?]

example : (snapshot memory).readByte? 2 = none := by
  change (memory.bytes.get? 2).map UInt8.ofBitVec = none
  simp [memory, Silmaril.Process.Memory.install, Std.ExtHashMap.get?_eq_getElem?]

example {after : Silmaril.Process.Memory}
    (written : memory.writeBytes 0 [0x43] = some after) :
    (snapshot after).readByte? 0 = some 0x43 := by
  change (after.bytes.get? 0).map UInt8.ofBitVec = some 0x43
  rw [Silmaril.Process.Memory.writeBytes_get written 0 (by decide)]
  rfl

example {after : Silmaril.Process.Memory}
    (written : memory.writeBytes 0 [0x43] = some after) :
    after.regions = memory.regions :=
  (Silmaril.Process.Memory.writeBytes_writesOnly written).1

end Silmaril.Machine.Memory.ProcessTests

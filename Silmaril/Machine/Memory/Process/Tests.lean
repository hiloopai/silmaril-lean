module
public import Silmaril.Machine.Memory.Agrees
public import Silmaril.Process.Memory
namespace Silmaril.Machine.Memory.ProcessTests
open Silmaril.Process

def snapshot (memory : Silmaril.Process.Memory) : Silmaril.Machine.Memory :=
  Silmaril.Machine.Memory.ofReader (fun a => (memory.bytes.get? a).map UInt8.ofBitVec)

private def memory : Silmaril.Process.Memory :=
  ⟨[⟨0, 2, ⟨true, true, false⟩⟩], Silmaril.Process.Memory.install ∅ 0 [0x41, 0x42]⟩

private def after : Silmaril.Process.Memory :=
  ⟨memory.regions, Silmaril.Process.Memory.install memory.bytes 0 [0x43]⟩

private theorem written : memory.writeBytes 0 [0x43] = some after := by
  simp [Silmaril.Process.Memory.writeBytes, memory, after,
    Silmaril.Process.Memory.checkSpan, Silmaril.Process.Memory.permits,
    Silmaril.Process.addressLimit, Silmaril.Process.Memory.install,
    Silmaril.Process.Region.Contains, Silmaril.Process.Permissions.allows]

example : (snapshot memory).readByte? 0 = some 0x41 := by
  change (memory.bytes.get? 0).map UInt8.ofBitVec = some 0x41
  simp [memory, Silmaril.Process.Memory.install, Std.ExtHashMap.get?_eq_getElem?]

example : (snapshot memory).readByte? 2 = none := by
  change (memory.bytes.get? 2).map UInt8.ofBitVec = none
  simp [memory, Silmaril.Process.Memory.install, Std.ExtHashMap.get?_eq_getElem?]

example : (snapshot after).readByte? 0 = some 0x43 := by
  change (after.bytes.get? 0).map UInt8.ofBitVec = some 0x43
  rw [Silmaril.Process.Memory.writeBytes_get written 0 (by decide)]
  rfl

example : (snapshot after).readByte? 1 = (snapshot memory).readByte? 1 := by
  change (after.bytes.get? 1).map UInt8.ofBitVec = (memory.bytes.get? 1).map UInt8.ofBitVec
  rw [(Silmaril.Process.Memory.writeBytes_writesOnly written).2 1 (Or.inr (by decide))]

example : (snapshot after).readByte? 2 = (snapshot memory).readByte? 2 := by
  change (after.bytes.get? 2).map UInt8.ofBitVec = (memory.bytes.get? 2).map UInt8.ofBitVec
  rw [(Silmaril.Process.Memory.writeBytes_writesOnly written).2 2 (Or.inr (by decide))]

example : after.regions = memory.regions :=
  (Silmaril.Process.Memory.writeBytes_writesOnly written).1

end Silmaril.Machine.Memory.ProcessTests

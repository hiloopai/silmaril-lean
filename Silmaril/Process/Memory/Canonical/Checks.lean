module

import Silmaril.Process.Memory.Canonical

@[expose] public section

namespace Silmaril.Process.Memory

private def oneRegion : Region :=
  ⟨0, 2, ⟨true, true, true⟩⟩

private def sample : Silmaril.Process.Memory :=
  ⟨[oneRegion], Silmaril.Process.Memory.install ∅ 0 [0, 0x2a]⟩

example : sample.backing.readByte? 0 = some 0 := by
  rw [backing_apply]
  have h := install_get (∅ : ByteMemory) 0 [0, 0x2a] 0 (by decide)
  rw [show sample.bytes.get? 0 = some (0 : BitVec 8) by simpa [sample] using h]
  exact congrArg some (bitVec_uint8_roundtrip 0)

example : sample.backing.readByte? 1 = some (UInt8.ofBitVec (42 : BitVec 8)) := by
  rw [backing_apply]
  have h := install_get (∅ : ByteMemory) 0 [0, 0x2a] 1 (by decide)
  rw [show sample.bytes.get? 1 = some (0x2a : BitVec 8) by simpa [sample] using h]
  rfl

example : sample.backing.readByte? 2 = none := by
  apply backing_none_or_zero
  simp [sample, Silmaril.Process.Memory.install]

example : Silmaril.Process.Memory.readBacking sample.bytes 17 0 = some [] := readBacking_zero _ _

example : recomposeBacking (project sample) sample.bytes = sample := recompose_project _

end Silmaril.Process.Memory

namespace Silmaril.Process.Memory

example : sample.readWith .read 0 2 = some [0, 0x2a] := by
  apply readWith_eq sample .read 0 [0, 0x2a]
  · rw [Permitted, checkSpan_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro offset bound
    have bound' : offset < 2 := by simpa using bound
    simp [sample, Memory.permits, oneRegion, Region.Contains, Permissions.allows, bound']
  · intro index bound
    have h := install_get (∅ : ByteMemory) 0 [0, 0x2a] index bound
    simpa [sample] using h

example : sample.readWith .execute 0 2 = some [0, 0x2a] := by
  apply readWith_eq sample .execute 0 [0, 0x2a]
  · rw [Permitted, checkSpan_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro offset bound
    have bound' : offset < 2 := by simpa using bound
    simp [sample, Memory.permits, oneRegion, Region.Contains, Permissions.allows, bound']
  · intro index bound
    have h := install_get (∅ : ByteMemory) 0 [0, 0x2a] index bound
    simpa [sample] using h

example {bytes : List Byte} {index : Nat}
    (read : sample.readWith .read 0 bytes.length = some bytes)
    (bound : index < bytes.length) :
    sample.backing.readByte? index = some (UInt8.ofBitVec (bytes[index])) := by
  simpa using readWith_backing_get read index bound

example {after : Silmaril.Process.Memory} {bytes : List Byte} {index : Nat}
    (written : sample.writeBytes 0 bytes = some after)
    (bound : index < bytes.length) :
    after.backing.readByte? index = some (UInt8.ofBitVec (bytes[index])) := by
  simpa using writeBytes_backing_get written index bound

example : sample.permits .read 2 = false ∧ sample.backing.readByte? 2 = none ∧
    sample.backing.readByte? 0 = some 0 := by
  simp [sample, Memory.permits, oneRegion, Region.Contains, Permissions.allows,
    backing_apply, Memory.install, Std.ExtHashMap.get?_eq_getElem?]

example {after : Silmaril.Process.Memory}
    (written : sample.writeBytes 0 [0x33] = some after) :
    after.regions = sample.regions :=
  (writeBytes_writesOnly written).1

example {after : Silmaril.Process.Memory}
    (written : sample.writeBytes 0 [0x33] = some after) :
    after.bytes.get? 2 = sample.bytes.get? 2 := by
  exact (writeBytes_writesOnly written).2 2 (by simp)

example {after : Silmaril.Process.Memory}
    (written : sample.writeBytes 0 [0x33] = some after) :
    after.backing.readByte? 2 = sample.backing.readByte? 2 := by
  exact writeBytes_backing_outside written (by simp)

end Silmaril.Process.Memory

namespace Silmaril.Process.Memory

example : sample.readWith .read 0 0 = some [] := by
  rw [Memory.readWith]
  have h : sample.checkSpan .read 0 0 = true := by
    simp [Memory.checkSpan, addressLimit]
  simp only [h, ↓reduceIte]
  exact readBacking_zero sample 0

example : sample.readWith .read addressLimit 0 = none := by
  simp [Memory.readWith, Memory.checkSpan, addressLimit]

end Silmaril.Process.Memory

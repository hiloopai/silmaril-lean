module

import Silmaril.Process.Memory.Canonical

@[expose] public section

namespace Silmaril.Process.Memory

example (memory : Silmaril.Process.Memory) :
    memory.backing.readByte? = memory.backing.readByte? := rfl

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

private def rwxRegion : Region :=
  ⟨0, 2, ⟨true, true, true⟩⟩

private def rwxSample : Silmaril.Process.Memory :=
  ⟨[rwxRegion], Silmaril.Process.Memory.install ∅ 0 [0, 0x2a]⟩

example : rwxSample.readWith .read 0 2 = some [0, 0x2a] := by
  apply readWith_eq rwxSample .read 0 [0, 0x2a]
  · rw [Permitted, checkSpan_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro offset bound
    have bound' : offset < 2 := by simpa using bound
    simp [rwxSample, Memory.permits, rwxRegion, Region.Contains, Permissions.allows, bound']
  · intro index bound
    have h := install_get (∅ : ByteMemory) 0 [0, 0x2a] index bound
    simpa [rwxSample] using h

example : rwxSample.readWith .execute 0 2 = some [0, 0x2a] := by
  apply readWith_eq rwxSample .execute 0 [0, 0x2a]
  · rw [Permitted, checkSpan_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro offset bound
    have bound' : offset < 2 := by simpa using bound
    simp [rwxSample, Memory.permits, rwxRegion, Region.Contains, Permissions.allows, bound']
  · intro index bound
    have h := install_get (∅ : ByteMemory) 0 [0, 0x2a] index bound
    simpa [rwxSample] using h

example {after : Silmaril.Process.Memory}
    (written : rwxSample.writeBytes 0 [0x33] = some after) :
    after.regions = rwxSample.regions :=
  (writeBytes_writesOnly written).1

example {after : Silmaril.Process.Memory}
    (written : rwxSample.writeBytes 0 [0x33] = some after) :
    after.bytes.get? 2 = rwxSample.bytes.get? 2 := by
  exact (writeBytes_writesOnly written).2 2 (by simp)

end Silmaril.Process.Memory

namespace Silmaril.Process.Memory

example : rwxSample.readWith .read 0 0 = some [] := by
  rw [Memory.readWith]
  have h : rwxSample.checkSpan .read 0 0 = true := by
    simp [Memory.checkSpan, addressLimit]
  simp only [h, ↓reduceIte]
  exact readBacking_zero rwxSample 0

example : rwxSample.readWith .read addressLimit 0 = none := by
  simp [Memory.readWith, Memory.checkSpan, addressLimit]

end Silmaril.Process.Memory

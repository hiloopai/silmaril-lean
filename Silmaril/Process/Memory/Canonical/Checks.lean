module

import Silmaril.Process.Memory.Canonical

namespace Silmaril.Process.Memory

private def code : Region := ⟨3, 1, ⟨false, false, true⟩⟩
private def data : Region := ⟨0, 3, ⟨true, true, false⟩⟩

-- The region order is deliberate. Address 2 is mapped and has no stored byte.
private def sample : Silmaril.Process.Memory :=
  ⟨[code, data], install (install ∅ 3 [0xcc]) 0 [0, 0x2a]⟩

private theorem storedZero : sample.backing.readByte? 0 = some 0 := by
  simp [backing_apply, sample, install, Std.ExtHashMap.get?_eq_getElem?]

private theorem hole : sample.backing.readByte? 2 = none := by
  rw [backing_eq_none_iff]
  simp [sample, install, Std.ExtHashMap.get?_eq_getElem?]

example : sample.backing.point 0 = {0} ∧ sample.backing.point 2 = ∅ :=
  ⟨sample.backing.point_some 0 0 storedZero, sample.backing.point_none 2 hole⟩

example : sample.checkSpan .read 2 1 = true ∧ sample.readWith .read 2 1 = none := by
  simp [sample, code, data, checkSpan, permits, Region.Contains, Permissions.allows,
    addressLimit, readWith, readBacking, install, Std.ExtHashMap.get?_eq_getElem?]

example : sample.readWith .read 0 2 = some [0, 0x2a] := by
  apply readWith_eq sample .read 0 [0, 0x2a]
  · decide
  · exact fun index bound => install_get _ 0 [0, 0x2a] index bound

-- The same stored byte is available to instruction fetch but denied to data reads.
private theorem fetched : sample.readWith .execute 3 1 = some [0xcc] := by
  have lookup : sample.bytes.get? 3 = some 0xcc :=
    (install_outside _ 0 [0, 0x2a] 3 (by decide)).trans (install_get ∅ 3 [0xcc] 0 (by decide))
  simp only [readWith, show sample.checkSpan .execute 3 1 = true by decide, ↓reduceIte,
    readBacking, lookup]
  rfl

example : sample.readWith .read 3 1 = none ∧ sample.readWith .execute 0 1 = none := by
  simp [sample, code, data, checkSpan, permits, Region.Contains, Permissions.allows,
    addressLimit, readWith]

example : sample.backing.readByte? 3 = some 0xcc :=
  readWith_backing_get fetched 0 (by decide)

private def updated : Silmaril.Process.Memory :=
  ⟨sample.regions, install sample.bytes 1 [0x33]⟩

private theorem written : sample.writeBytes 1 [0x33] = some updated := by
  simp [writeBytes, updated, sample, code, data, checkSpan, permits, Region.Contains,
    Permissions.allows, addressLimit]

example : (project updated).regions = [code, data] :=
  writeBytes_project_regions written

example : updated.backing.readByte? 1 = some 0x33 :=
  writeBytes_backing_get written 0 (by decide)

example : updated.backing.readByte? 0 = some 0 :=
  (writeBytes_backing_outside written (location := 0) (by decide)).trans storedZero

example : updated.backing.readByte? 2 = none :=
  (writeBytes_backing_outside written (location := 2) (by decide)).trans hole

-- Writing zero to the mapped hole makes a checked read succeed.
example : ∃ after, sample.writeBytes 2 [0] = some after ∧
    after.backing.readByte? 2 = some 0 ∧ after.readWith .read 2 1 = some [0] := by
  let filled := { sample with bytes := install sample.bytes 2 [0] }
  have put : sample.writeBytes 2 [0] = some filled := by
    simp [writeBytes, filled, show sample.checkSpan .write 2 1 = true by decide]
  refine ⟨filled, put, writeBytes_backing_get put 0 (by decide), ?_⟩
  exact readWith_eq filled .read 2 [0] (by decide) (writeBytes_get put)

example : recomposeBacking (project sample) sample.bytes = sample := recompose_project _

example : project (recomposeBacking (project sample) sample.bytes) = project sample :=
  project_recomposeBacking _ _ (fun address => (backing_apply sample address).symm)

-- Retaining regions alone cannot recover the original stored zero.
example : ¬ BackingAgreement (recomposeBacking (project sample) ∅) sample.backing := by
  intro h
  have atZero := h 0
  rw [storedZero, backing_apply, recomposeBacking_bytes] at atZero
  simp at atZero

example : sample.readWith .read 17 0 = some [] := by
  simp [readWith, checkSpan, addressLimit, readBacking]

example : sample.readWith .read addressLimit 0 = none := by
  simp [readWith, checkSpan]

end Silmaril.Process.Memory

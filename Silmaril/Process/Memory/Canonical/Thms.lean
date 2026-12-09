module

public import Silmaril.Process.Memory.Canonical.Defs

@[expose] public section

namespace Silmaril.Process.Memory

@[simp] theorem backing_apply (memory : Silmaril.Process.Memory) (address : Nat) :
    memory.backing.readByte? address = (memory.bytes.get? address).map UInt8.ofBitVec := by
  simp [backing]

@[simp] theorem backing_agrees (memory : Silmaril.Process.Memory) :
    BackingAgreement memory memory.backing := by
  intro address
  rfl

/-- The value projection has the canonical point graph supplied by `Memory.point`. -/
theorem backing_point_mem_iff (memory : Silmaril.Process.Memory) (address : Nat)
    (byte : UInt8) :
    byte ∈ memory.backing.point address ↔ memory.backing.readByte? address = some byte := by
  exact (memory.backing.readByte?_iff address byte).symm

/-- A present process byte projects to the corresponding canonical value. -/
theorem backing_of_get {memory : Silmaril.Process.Memory} {address : Nat}
    {byte : BitVec 8} (h : memory.bytes.get? address = some byte) :
    memory.backing.readByte? address = some (UInt8.ofBitVec byte) := by
  rw [backing_apply, h]
  rfl

/-- A canonical value comes from exactly one finite-map byte, up to the lossless conversion. -/
theorem backing_eq_some_iff {memory : Silmaril.Process.Memory} {address : Nat}
    {byte : UInt8} :
    memory.backing.readByte? address = some byte ↔
      ∃ raw, memory.bytes.get? address = some raw ∧ UInt8.ofBitVec raw = byte := by
  rw [backing_apply, Option.map_eq_some_iff]

/-- A successful permission-checked read agrees with the canonical backing at each lane. -/
theorem readWith_backing_get {memory : Silmaril.Process.Memory} {access : Access}
    {address length : Nat} {bytes : List Byte}
    (read : memory.readWith access address length = some bytes)
    (index : Nat) (bound : index < bytes.length) :
    memory.backing.readByte? (address + index) = some (UInt8.ofBitVec (bytes[index])) := by
  rw [backing_apply, readWith_get read index bound]
  rfl

/-- A successful checked write projects each written byte through the canonical backing. -/
theorem writeBytes_backing_get {before after : Silmaril.Process.Memory}
    {address : Nat} {bytes : List Byte}
    (written : before.writeBytes address bytes = some after)
    (index : Nat) (bound : index < bytes.length) :
    after.backing.readByte? (address + index) = some (UInt8.ofBitVec (bytes[index])) := by
  rw [backing_apply, writeBytes_get written index bound]
  rfl

/-- A checked write preserves the full ordered list, including all permissions. -/
theorem writeBytes_project_regions {before after : Silmaril.Process.Memory}
    {address : Nat} {bytes : List Byte}
    (written : before.writeBytes address bytes = some after) :
    (project after).regions = (project before).regions :=
  (writeBytes_writesOnly written).1

/-- A checked write preserves projected backing outside the written interval. -/
theorem writeBytes_backing_outside {before after : Silmaril.Process.Memory}
    {address : Nat} {bytes : List Byte}
    (written : before.writeBytes address bytes = some after) {location : Nat}
    (outside : location < address ∨ address + bytes.length ≤ location) :
    after.backing.readByte? location = before.backing.readByte? location := by
  rw [backing_apply, backing_apply, (writeBytes_writesOnly written).2 location outside]

@[simp] theorem project_regions (memory : Silmaril.Process.Memory) :
    (project memory).regions = memory.regions := rfl

@[simp] theorem project_backing (memory : Silmaril.Process.Memory) :
    (project memory).backing = memory.backing := rfl

@[simp] theorem recomposeBacking_regions (projection : Projection) (bytes : ByteMemory) :
    (recomposeBacking projection bytes).regions = projection.regions := rfl

@[simp] theorem recomposeBacking_bytes (projection : Projection) (bytes : ByteMemory) :
    (recomposeBacking projection bytes).bytes = bytes := rfl

/-- `UInt8` and eight-bit `BitVec` preserve every byte in both directions. -/
theorem bitVec_uint8_roundtrip (byte : UInt8) :
    UInt8.ofBitVec byte.toBitVec = byte := by
  exact UInt8.ofBitVec_toBitVec byte

theorem uint8_bitVec_roundtrip (byte : BitVec 8) :
    (UInt8.ofBitVec byte).toBitVec = byte := by
  rfl

/-- Recomposition with the original finite map preserves both fields. -/
theorem recompose_project (memory : Silmaril.Process.Memory) :
    recomposeBacking (project memory) memory.bytes = memory := by
  rfl

/-- Agreement requires the supplied map to match the canonical reader, including holes. -/
theorem recomposeBacking_agrees (projection : Projection) (bytes : ByteMemory)
    (h : ∀ address, (bytes.get? address).map UInt8.ofBitVec = projection.backing.readByte? address) :
    BackingAgreement (recomposeBacking projection bytes) projection.backing := by
  exact h

/-- Reprojection recovers the original projection when the supplied finite map agrees. -/
theorem project_recomposeBacking (projection : Projection) (bytes : ByteMemory)
    (h : ∀ address, (bytes.get? address).map UInt8.ofBitVec = projection.backing.readByte? address) :
    project (recomposeBacking projection bytes) = projection :=
  congrArg (Projection.mk projection.regions)
    (Silmaril.Machine.Memory.ext_readByte? (recomposeBacking_agrees projection bytes h))

/-- An absent byte stays absent even at a mapped address. -/
theorem backing_none_or_zero (memory : Silmaril.Process.Memory) (address : Nat)
    (h : memory.bytes.get? address = none) : memory.backing.readByte? address = none := by
  rw [backing_apply, h]
  rfl

theorem backing_zero (memory : Silmaril.Process.Memory) (address : Nat)
    (h : memory.bytes.get? address = some (0 : BitVec 8)) :
    memory.backing.readByte? address = some 0 := by
  rw [backing_apply, h]
  rfl

/-- A zero-length backing read is the canonical empty result. -/
theorem readBacking_zero (memory : Silmaril.Process.Memory) (address : Nat) :
    readBacking memory.bytes address 0 = some [] := by
  rfl

/-- Mapping metadata remains available after projection. -/
theorem project_preserves_permits (memory : Silmaril.Process.Memory) (access : Access)
    (address : Nat) :
    (⟨(project memory).regions, memory.bytes⟩ : Silmaril.Process.Memory).permits access address =
      memory.permits access address := by
  rfl

end Silmaril.Process.Memory

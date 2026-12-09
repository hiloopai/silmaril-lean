module

public import Silmaril.Machine.BNIL.Defs
public import Silmaril.Proofs.Machine.BNIL.Core
public import Silmaril.Proofs.Machine.BNIL.SailSound
public import Silmaril.Proofs.Machine.BNIL.VeIRSound

public section

namespace Silmaril.Machine.BNIL

theorem mask_idempotent (width : Nat) (word : UInt64) :
    mask width (mask width word) = mask width word := by
  simp [mask, UInt64.and_assoc, UInt64.and_self]

theorem byteAt_big_eq_little (value : UInt64) (width offset : Nat) :
    byteAt .big width offset value = byteAt .little width (width - 1 - offset) value := by
  rfl

theorem byteAt_single (value : UInt64) (endian : Endian) :
    byteAt endian 1 0 value = value.toUInt8 := by
  cases endian <;> simp [byteAt, byteShift]

theorem load_store_byte (memory : Memory) (address : UInt64) (value : UInt8) (endian : Endian) :
    loadBytes (storeBytes memory address 1 endian value.toUInt64) address 1 endian =
      .ok value.toUInt64 := by
  cases endian <;>
    simp [loadBytes, storeBytes, byteAt, byteShift, Std.HashMap.getElem?_insert] <;> rfl

theorem run_deterministic {p : Program} {layout : MemoryLayout} {tag : UInt64}
    {id : Nat} {args : List UInt64} {initial : State} {fuel : Nat} {a b : UInt64 × State}
    (ha : run p layout tag id args initial fuel = .ok a)
    (hb : run p layout tag id args initial fuel = .ok b) : a = b :=
  Except.ok.inj (ha.symm.trans hb)

end Silmaril.Machine.BNIL

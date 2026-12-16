module

public import Silmaril.Machine.VirtualAddress.Pointer.Defs
public import Silmaril.Machine.VirtualAddress.Thms
public import Silmaril.Prelude.Pointer.Thms

/-! # Virtual words as pointer carriers, independent of codecs -/

@[expose] public section
namespace Silmaril.Machine.VirtualAddress
open ScalarABI
variable {w : Width} {p : Part} {e : Endpoints} {n : Bool} {A : Type}

instance : AddressWord (Address w p e) where
  width := 8
  positive := by decide
  address x := x.raw.toNat
  bound x := x.raw.toNat_lt
  injective := fun _ _ h => Address.ext (UInt64.toNat_inj.mp h)
  null? := Address.ofUInt64? 0
  null_iff x := by rw [Address.ofUInt64?_eq_some_iff, eq_comm, ← UInt64.toNat_inj]; rfl

instance (abi : A) [ABI.Aligned abi CScalar] [h : PointerWidth abi UInt64] :
    PointerWidth abi (Address w p e) := ⟨h.eq⟩

instance : AddressWord.HasNull (Address w .both .full) := ⟨by cases w <;> decide⟩
instance : AddressWord.HasNull (Address w .low .full) := ⟨by cases w <;> decide⟩

namespace Ptr

/-- Select zero even in a nullable high half, where zero is outside the address range. -/
def zero? (w : Width) (p : Part) (e : Endpoints) : (n : Bool) → Option (Ptr w p e n)
  | true => some Null.null
  | false => none

theorem zero?_eq_some (x : Ptr w p e n) : zero? w p e n = some x ↔ x.raw = 0 := by
  cases n
  · simp [zero?, x.live.1]
  · exact ⟨fun h => congrArg raw (Option.some.inj h).symm, fun h => congrArg some (Restricted.ext h.symm)⟩

instance : Pointer (Ptr w p e n) where
  word := {
    width := 8, positive := by decide
    address := fun x => x.raw.toNat
    bound := fun x => x.raw.toNat_lt
    injective := fun _ _ h => Restricted.ext (UInt64.toNat_inj.mp h)
    null? := zero? w p e n
    null_iff := fun x => by rw [zero?_eq_some, ← UInt64.toNat_inj]; rfl
  }

theorem nullable : Pointer.nullable (Ptr w p e n) = n := by cases n <;> rfl

instance : Pointer.LawfulNull (Ptr w p e true) := ⟨rfl⟩

instance (abi : A) [ABI.Aligned abi CScalar] [h : PointerWidth abi UInt64] :
    PointerWidth abi (Ptr w p e n) := ⟨h.eq⟩

instance : PointerIn Target.x86_64SysV (Ptr w p e n) := ⟨rfl, rfl⟩
instance : PointerIn Target.win64 (Ptr w p e n) := ⟨rfl, rfl⟩

theorem not_i386 : ¬PointerIn Target.i386SysV (Ptr w p e n) :=
  fun h => (by decide : 8 ≠ 4) (h.slot_width Target.i386SysV)

end Ptr
end Silmaril.Machine.VirtualAddress

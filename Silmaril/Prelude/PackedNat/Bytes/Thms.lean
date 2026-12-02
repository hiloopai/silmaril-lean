module

public import Silmaril.Prelude.PackedNat.Bytes.Defs
public import Silmaril.Prelude.PackedNat.Thms
import Silmaril.Proofs.Prelude.PackedNat.Bytes

/-! # Fixed-width bounded naturals as little-endian bytes: theorems

Lengths, both round trips (for a width that is a multiple of 8), high-end zero padding of short
lists, rejection of long lists, and the explicit wrap. Proofs are in
`Silmaril.Proofs.Prelude.PackedNat.Bytes`.
-/

@[expose] public section

namespace Silmaril.PackedNat

variable {bits : Nat}

@[simp] theorem length_toListLE (x : PackedNat bits) : x.toListLE.length = bits / 8 :=
  KBytes.length_unpack _ _

/-- Byte `i` of the list is `getByte i`. -/
theorem getElem?_toListLE (x : PackedNat bits) {i : Nat} (h : i < bits / 8) :
    x.toListLE[i]? = some (x.getByte i) :=
  Proofs.Prelude.PackedNat.Bytes.getElem?_toListLE x h

theorem ofListLE?_eq_some_iff (bs : List UInt8) (x : PackedNat bits) :
    ofListLE? bs = some x ↔ bs.length ≤ bits / 8 ∧ x.val = KBytes.leVal bs :=
  Proofs.Prelude.PackedNat.Bytes.ofListLE?_eq_some_iff bs x

/-- The checked constructor rejects exactly the lists longer than `bits / 8`. -/
theorem ofListLE?_eq_none_iff (bs : List UInt8) :
    (ofListLE? bs : Option (PackedNat bits)) = none ↔ bits / 8 < bs.length :=
  Proofs.Prelude.PackedNat.Bytes.ofListLE?_eq_none_iff bs

/-- A short list is zero-padded at the high end. -/
theorem toListLE_of_ofListLE? {bs : List UInt8} {x : PackedNat bits} (h : ofListLE? bs = some x) :
    x.toListLE = bs ++ List.replicate (bits / 8 - bs.length) 0 :=
  Proofs.Prelude.PackedNat.Bytes.toListLE_of_ofListLE? h

theorem getByte_of_ofListLE? {bs : List UInt8} {x : PackedNat bits} (h : ofListLE? bs = some x)
    (i : Nat) : x.getByte i = bs[i]?.getD 0 :=
  Proofs.Prelude.PackedNat.Bytes.getByte_of_ofListLE? h i

/-- A list of exactly `bits / 8` bytes round-trips. -/
theorem toListLE_of_ofListLE?_of_length {bs : List UInt8} {x : PackedNat bits}
    (h : ofListLE? bs = some x) (hl : bs.length = bits / 8) : x.toListLE = bs := by
  rw [toListLE_of_ofListLE? h, hl, Nat.sub_self, List.replicate_zero, List.append_nil]

@[simp] theorem ofListLE?_toListLE (h8 : bits % 8 = 0) (x : PackedNat bits) :
    ofListLE? x.toListLE = some x :=
  Proofs.Prelude.PackedNat.Bytes.ofListLE?_toListLE h8 x

theorem toListLE_injective (h8 : bits % 8 = 0) {x y : PackedNat bits}
    (h : x.toListLE = y.toListLE) : x = y :=
  Option.some.inj ((ofListLE?_toListLE h8 x).symm.trans (h ▸ ofListLE?_toListLE h8 y))

@[simp] theorem ofListLE?_nil : (ofListLE? [] : Option (PackedNat bits)) = some 0 :=
  (ofListLE?_eq_some_iff _ _).2 ⟨Nat.zero_le _, rfl⟩

@[simp] theorem toListLE_zero : (0 : PackedNat bits).toListLE = List.replicate (bits / 8) 0 := by
  rw [toListLE_of_ofListLE? ofListLE?_nil]; rfl

@[simp] theorem val_ofListLEWrap (bs : List UInt8) :
    (ofListLEWrap bs : PackedNat bits).val = KBytes.leVal bs % 2 ^ bits :=
  val_ofNatWrap _

/-- On lists that fit, the wrapping constructor is the checked one. -/
theorem ofListLE?_eq_some_ofListLEWrap {bs : List UInt8} (h : bs.length ≤ bits / 8) :
    (ofListLE? bs : Option (PackedNat bits)) = some (ofListLEWrap bs) :=
  (ofListLE?_eq_some_iff _ _).2
    ⟨h, by rw [val_ofListLEWrap, Nat.mod_eq_of_lt (leVal_lt_of_length_le h)]⟩

end Silmaril.PackedNat

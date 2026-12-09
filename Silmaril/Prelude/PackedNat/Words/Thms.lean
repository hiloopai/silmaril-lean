module

public import Silmaril.Prelude.PackedNat.Words.Defs
public import Silmaril.Prelude.PackedNat.Thms
import Silmaril.Proofs.Prelude.PackedNat.Words

/-! # Small widths: theorems

Both inverse laws for every native-word conversion and every rung of the split/join ladder, the
numeric value of each join, and byte limbs as 8-bit slices. Proofs are in
`Silmaril.Proofs.Prelude.PackedNat.Words`.
-/

@[expose] public section

namespace Silmaril

namespace PackedNat

/-! ## Native words -/

@[simp] theorem toUInt8_ofUInt8 (u : UInt8) : toUInt8 (ofUInt8 u) = u := UInt8.ofNatLT_toNat u
@[simp] theorem ofUInt8_toUInt8 (x : PackedNat 8) : ofUInt8 (toUInt8 x) = x := rfl
@[simp] theorem toUInt16_ofUInt16 (u : UInt16) : toUInt16 (ofUInt16 u) = u :=
  UInt16.ofNatLT_toNat u
@[simp] theorem ofUInt16_toUInt16 (x : PackedNat 16) : ofUInt16 (toUInt16 x) = x := rfl
@[simp] theorem toUInt32_ofUInt32 (u : UInt32) : toUInt32 (ofUInt32 u) = u :=
  UInt32.ofNatLT_toNat u
@[simp] theorem ofUInt32_toUInt32 (x : PackedNat 32) : ofUInt32 (toUInt32 x) = x := rfl
@[simp] theorem toUInt64_ofUInt64 (u : UInt64) : toUInt64 (ofUInt64 u) = u :=
  UInt64.ofNatLT_toNat u
@[simp] theorem ofUInt64_toUInt64 (x : PackedNat 64) : ofUInt64 (toUInt64 x) = x := rfl

@[simp] theorem val_ofUInt8 (u : UInt8) : (ofUInt8 u).val = u.toNat := rfl
@[simp] theorem toNat_toUInt8 (x : PackedNat 8) : (toUInt8 x).toNat = x.val := rfl
@[simp] theorem val_ofUInt16 (u : UInt16) : (ofUInt16 u).val = u.toNat := rfl
@[simp] theorem toNat_toUInt16 (x : PackedNat 16) : (toUInt16 x).toNat = x.val := rfl
@[simp] theorem val_ofUInt32 (u : UInt32) : (ofUInt32 u).val = u.toNat := rfl
@[simp] theorem toNat_toUInt32 (x : PackedNat 32) : (toUInt32 x).toNat = x.val := rfl
@[simp] theorem val_ofUInt64 (u : UInt64) : (ofUInt64 u).val = u.toNat := rfl
@[simp] theorem toNat_toUInt64 (x : PackedNat 64) : (toUInt64 x).toNat = x.val := rfl

@[simp] theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b :=
  Proofs.Prelude.PackedNat.Words.toBool_ofBool b
@[simp] theorem ofBool_toBool (x : PackedNat 1) : ofBool (toBool x) = x :=
  Proofs.Prelude.PackedNat.Words.ofBool_toBool x

/-- Byte `i` is the 8-bit slice at bit `8 * i`, as a native byte limb. -/
theorem getByte_eq_toUInt8 {bits : Nat} (x : PackedNat bits) (i : Nat) :
    x.getByte i = toUInt8 (x.getSlice (8 * i) 8) :=
  UInt8.toNat_inj.1 (toNat_byte_eq_slice x.val i)

/-! ## The ladder -/

@[simp] theorem splitU64_joinU32 (lo hi : UInt32) : splitU64 (joinU32 lo hi) = (lo, hi) :=
  Proofs.Prelude.PackedNat.Words.splitU64_joinU32 lo hi
@[simp] theorem joinU32_splitU64 (u : UInt64) : joinU32 (splitU64 u).1 (splitU64 u).2 = u :=
  Proofs.Prelude.PackedNat.Words.joinU32_splitU64 u
theorem toNat_joinU32 (lo hi : UInt32) : (joinU32 lo hi).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
  val_join _ _

@[simp] theorem splitU32_joinU16 (lo hi : UInt16) : splitU32 (joinU16 lo hi) = (lo, hi) :=
  Proofs.Prelude.PackedNat.Words.splitU32_joinU16 lo hi
@[simp] theorem joinU16_splitU32 (u : UInt32) : joinU16 (splitU32 u).1 (splitU32 u).2 = u :=
  Proofs.Prelude.PackedNat.Words.joinU16_splitU32 u
theorem toNat_joinU16 (lo hi : UInt16) : (joinU16 lo hi).toNat = lo.toNat + 2 ^ 16 * hi.toNat :=
  val_join _ _

@[simp] theorem splitU16_joinU8 (lo hi : UInt8) : splitU16 (joinU8 lo hi) = (lo, hi) :=
  Proofs.Prelude.PackedNat.Words.splitU16_joinU8 lo hi
@[simp] theorem joinU8_splitU16 (u : UInt16) : joinU8 (splitU16 u).1 (splitU16 u).2 = u :=
  Proofs.Prelude.PackedNat.Words.joinU8_splitU16 u
theorem toNat_joinU8 (lo hi : UInt8) : (joinU8 lo hi).toNat = lo.toNat + 2 ^ 8 * hi.toNat :=
  val_join _ _

@[simp] theorem splitU8_joinU4 (lo hi : PackedNat 4) : splitU8 (joinU4 lo hi) = (lo, hi) :=
  Proofs.Prelude.PackedNat.Words.splitU8_joinU4 lo hi
@[simp] theorem joinU4_splitU8 (u : UInt8) : joinU4 (splitU8 u).1 (splitU8 u).2 = u :=
  Proofs.Prelude.PackedNat.Words.joinU4_splitU8 u
theorem toNat_joinU4 (lo hi : PackedNat 4) : (joinU4 lo hi).toNat = lo.val + 2 ^ 4 * hi.val :=
  val_join _ _

@[simp] theorem splitU2_joinU1 (lo hi : Bool) : splitU2 (joinU1 lo hi) = (lo, hi) :=
  Proofs.Prelude.PackedNat.Words.splitU2_joinU1 lo hi
@[simp] theorem joinU1_splitU2 (x : PackedNat 2) : joinU1 (splitU2 x).1 (splitU2 x).2 = x :=
  Proofs.Prelude.PackedNat.Words.joinU1_splitU2 x
theorem val_joinU1 (lo hi : Bool) : (joinU1 lo hi).val = lo.toNat + 2 * hi.toNat :=
  val_join _ _

end PackedNat

@[simp] theorem Packed128.toU64s_ofU64s (lo hi : UInt64) :
    (Packed128.ofU64s lo hi).toU64s = (lo, hi) :=
  Proofs.Prelude.PackedNat.Words.toU64s_ofU64s lo hi

@[simp] theorem Packed128.ofU64s_toU64s (x : Packed128) :
    Packed128.ofU64s x.toU64s.1 x.toU64s.2 = x :=
  Proofs.Prelude.PackedNat.Words.ofU64s_toU64s x

theorem Packed128.val_ofU64s (lo hi : UInt64) :
    (Packed128.ofU64s lo hi).val = lo.toNat + 2 ^ 64 * hi.toNat :=
  PackedNat.val_join _ _

end Silmaril

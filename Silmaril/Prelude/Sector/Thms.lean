module

public import Silmaril.Prelude.Sector.Defs
import Silmaril.Proofs.Prelude.Sector.Basic

/-! # Sectors: theorems

Extensionality, bounds, byte access and update, the fixed-size byte round trips in both byte
orders, the checked and wrapping constructors, and the order. Proofs longer than a few lines are
in `Silmaril.Proofs.Prelude.Sector.Basic`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Sector

/-! ## Extensionality and bounds -/

@[ext] theorem ext {s t : Sector} (h : s.val = t.val) : s = t :=
  Proofs.Prelude.Sector.Sector.ext_val h

-- `@[ext]` also declares `Sector.ext_iff : s = t ↔ s.val = t.val`.

theorem val_injective : Function.Injective val := fun _ _ => ext

/-- The bound in bytes: `2 ^ 4096 = 256 ^ 512`. -/
theorem two_pow_4096 : (2 : Nat) ^ 4096 = 256 ^ 512 := Proofs.Prelude.Sector.two_pow_4096

theorem val_lt (s : Sector) : s.val < 256 ^ 512 := two_pow_4096 ▸ s.isLt

/-- Two sectors are equal when all their bytes are. -/
theorem ext_getByte {s t : Sector} (h : ∀ i, getByte s i = getByte t i) : s = t :=
  Proofs.Prelude.Sector.Sector.ext_getByte h

/-! ## Constructors -/

@[simp] theorem zero_val : zero.val = 0 := rfl

@[simp] theorem ofNatLt_val (n : Nat) (h : n < 2 ^ 4096) : (ofNatLt n h).val = n := rfl

@[simp] theorem ofNatWrap_val (n : Nat) : (ofNatWrap n).val = n % 2 ^ 4096 := rfl

theorem ofNatWrap_val_of_lt {n : Nat} (h : n < 2 ^ 4096) : (ofNatWrap n).val = n :=
  Proofs.Prelude.Sector.Sector.ofNatWrap_of_lt h

@[simp] theorem ofNatWrap_val_self (s : Sector) : ofNatWrap s.val = s :=
  Proofs.Prelude.Sector.Sector.ofNatWrap_val_self s

/-- The checked constructor succeeds exactly on the value of its result. -/
theorem ofNat?_eq_some_iff (n : Nat) (s : Sector) : ofNat? n = some s ↔ s.val = n :=
  Proofs.Prelude.Sector.Sector.ofNat?_eq_some_iff n s

/-- The checked constructor fails exactly from `2 ^ 4096` on. -/
theorem ofNat?_eq_none_iff (n : Nat) : ofNat? n = none ↔ 2 ^ 4096 ≤ n :=
  Proofs.Prelude.Sector.Sector.ofNat?_eq_none_iff n

@[simp] theorem ofNat?_val (s : Sector) : ofNat? s.val = some s :=
  Proofs.Prelude.Sector.Sector.ofNat?_val s

/-- Where the checked constructor succeeds, it agrees with the wrapping one. -/
theorem ofNat?_eq_some_ofNatWrap {n : Nat} (h : n < 2 ^ 4096) : ofNat? n = some (ofNatWrap n) :=
  (ofNat?_eq_some_iff n _).mpr (ofNatWrap_val_of_lt h)

/-! ## Bytes -/

theorem length_toListLE (s : Sector) : (toListLE s).length = 512 :=
  Proofs.Prelude.Sector.Sector.length_toListLE s

theorem toList_toBytesLE (s : Sector) : (toBytesLE s).toList = toListLE s :=
  Proofs.Prelude.Sector.Sector.toList_toBytesLE s

/-- Position `i` of the little-endian bytes is byte `i`. -/
theorem getElem_toBytesLE (s : Sector) (i : Nat) (h : i < 512) :
    (toBytesLE s)[i] = getByte s ⟨i, h⟩ :=
  Proofs.Prelude.Sector.Sector.getElem_toBytesLE s i h

/-- Position `i` of the big-endian bytes is byte `511 - i`. -/
theorem getElem_toBytesBE (s : Sector) (i : Nat) (h : i < 512) :
    (toBytesBE s)[i] = getByte s ⟨511 - i, by omega⟩ :=
  Proofs.Prelude.Sector.Sector.getElem_toBytesBE s i h

/-- Byte `i` is digit `i` of `val` in base 256. -/
theorem getByte_toNat (s : Sector) (i : Fin 512) :
    (getByte s i).toNat = s.val / 256 ^ i.val % 256 :=
  Proofs.Prelude.Sector.Sector.getByte_toNat s i

theorem toBytesBE_eq_reverse (s : Sector) : toBytesBE s = (toBytesLE s).reverse :=
  Proofs.Prelude.Sector.Sector.toBytesBE_eq_reverse s

theorem ofBytesBE_eq (v : Vector UInt8 512) : ofBytesBE v = ofBytesLE v.reverse :=
  Proofs.Prelude.Sector.Sector.ofBytesBE_eq v

theorem toList_toBytesBE (s : Sector) : (toBytesBE s).toList = toListBE s :=
  Proofs.Prelude.Sector.Sector.toList_toBytesBE s

theorem ofBytesLE_val (v : Vector UInt8 512) : (ofBytesLE v).val = KBytes.leVal v.toList :=
  Proofs.Prelude.Sector.Sector.ofBytesLE_val v

@[simp] theorem ofBytesLE_toBytesLE (s : Sector) : ofBytesLE (toBytesLE s) = s :=
  Proofs.Prelude.Sector.Sector.ofBytesLE_toBytesLE s

@[simp] theorem toBytesLE_ofBytesLE (v : Vector UInt8 512) : toBytesLE (ofBytesLE v) = v :=
  Proofs.Prelude.Sector.Sector.toBytesLE_ofBytesLE v

@[simp] theorem ofBytesBE_toBytesBE (s : Sector) : ofBytesBE (toBytesBE s) = s :=
  Proofs.Prelude.Sector.Sector.ofBytesBE_toBytesBE s

@[simp] theorem toBytesBE_ofBytesBE (v : Vector UInt8 512) : toBytesBE (ofBytesBE v) = v :=
  Proofs.Prelude.Sector.Sector.toBytesBE_ofBytesBE v

theorem toBytesLE_injective : Function.Injective toBytesLE := fun s t h => by
  rw [← ofBytesLE_toBytesLE s, h, ofBytesLE_toBytesLE]

theorem toBytesBE_injective : Function.Injective toBytesBE := fun s t h => by
  rw [← ofBytesBE_toBytesBE s, h, ofBytesBE_toBytesBE]

/-- The checked list constructor succeeds exactly on the bytes of its result. -/
theorem ofListLE?_eq_some_iff (bs : List UInt8) (s : Sector) :
    ofListLE? bs = some s ↔ toListLE s = bs :=
  Proofs.Prelude.Sector.Sector.ofListLE?_eq_some_iff bs s

/-- The checked list constructor fails exactly on lists not of 512 bytes. -/
theorem ofListLE?_eq_none_iff (bs : List UInt8) : ofListLE? bs = none ↔ bs.length ≠ 512 :=
  Proofs.Prelude.Sector.Sector.ofListLE?_eq_none_iff bs

@[simp] theorem ofListLE?_toListLE (s : Sector) : ofListLE? (toListLE s) = some s :=
  Proofs.Prelude.Sector.Sector.ofListLE?_toListLE s

@[simp] theorem ofListBE?_toListBE (s : Sector) : ofListBE? (toListBE s) = some s := by
  rw [ofListBE?, toListBE, List.reverse_reverse, ofListLE?_toListLE]

@[simp] theorem getByte_zero (i : Fin 512) : getByte zero i = 0 :=
  Proofs.Prelude.Sector.Sector.getByte_zero i

theorem toBytesLE_zero : toBytesLE zero = Vector.replicate 512 0 :=
  Proofs.Prelude.Sector.Sector.toBytesLE_zero

/-! ## Byte update -/

/-- `setByte` never wraps: its value is the spliced number itself. -/
theorem setByte_val (s : Sector) (i : Fin 512) (b : UInt8) :
    (setByte s i b).val =
      s.val % 256 ^ i.val + 256 ^ i.val * (b.toNat + 256 * (s.val / 256 ^ (i.val + 1))) :=
  Proofs.Prelude.Sector.Sector.setByte_val s i b

@[simp] theorem getByte_setByte_self (s : Sector) (i : Fin 512) (b : UInt8) :
    getByte (setByte s i b) i = b :=
  Proofs.Prelude.Sector.Sector.getByte_setByte_self s i b

theorem getByte_setByte_of_ne (s : Sector) {i j : Fin 512} (h : i ≠ j) (b : UInt8) :
    getByte (setByte s i b) j = getByte s j :=
  Proofs.Prelude.Sector.Sector.getByte_setByte_of_ne s h b

@[simp] theorem setByte_getByte (s : Sector) (i : Fin 512) : setByte s i (getByte s i) = s :=
  Proofs.Prelude.Sector.Sector.setByte_getByte s i

@[simp] theorem setByte_setByte (s : Sector) (i : Fin 512) (b c : UInt8) :
    setByte (setByte s i b) i c = setByte s i c :=
  Proofs.Prelude.Sector.Sector.setByte_setByte s i b c

/-- `setByte` is `Vector.set` on the little-endian bytes. -/
theorem toBytesLE_setByte (s : Sector) (i : Fin 512) (b : UInt8) :
    toBytesLE (setByte s i b) = (toBytesLE s).set i b :=
  Proofs.Prelude.Sector.Sector.toBytesLE_setByte s i b

/-! ## Order -/

theorem le_iff (s t : Sector) : s ≤ t ↔ s.val ≤ t.val := Iff.rfl

theorem lt_iff (s t : Sector) : s < t ↔ s.val < t.val := Iff.rfl

theorem compare_eq (s t : Sector) : compare s t = compare s.val t.val := rfl

/-- The numeric order is the lexicographic order of the big-endian bytes (as `memcmp`). -/
theorem lt_iff_toListBE_lt (s t : Sector) : s < t ↔ toListBE s < toListBE t :=
  Proofs.Prelude.Sector.Sector.lt_iff_toListBE_lt s t

theorem le_antisymm {s t : Sector} (h₁ : s ≤ t) (h₂ : t ≤ s) : s = t :=
  ext (Nat.le_antisymm h₁ h₂)

theorem le_total (s t : Sector) : s ≤ t ∨ t ≤ s := Nat.le_total s.val t.val

theorem zero_le (s : Sector) : zero ≤ s := Nat.zero_le s.val

end Silmaril.Sector

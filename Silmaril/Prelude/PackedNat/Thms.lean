module

public import Silmaril.Prelude.PackedNat.Defs
public import Silmaril.Prelude.Sector.Digits.Defs
import Silmaril.Proofs.Prelude.PackedNat.Basic

/-! # Fixed-width bounded natural numbers: theorems

* **Symbolic views.** Each shift/mask operation equals its division/modulo/power form:
  `mask_eq`, `slice_eq`, `setSlice_eq`, `shiftRight_mul_eight`, `slice_byte`, `toNat_byte`.
  For instance, the byte read at shift `24` is the division by `256 ^ 3`
  (`slice_byte v 3 : slice v (8 * 3) 8 = v / 256 ^ 3 % 256`).
* **Agreement with `Base256`.** `byte_eq_digit` and `setSlice_byte` identify the byte read and
  write with `Base256.digit` and `Base256.setDigit`, the operations behind `Sector`,
  `Blake3Page` and `Machine.PageStorage`.
* **Round trips.** `split`/`join` (`low_join`, `high_join`, `join_low_high`, `split_join`,
  `join_split`), the constructors (`ofNatWrap_val`, `ofNat?_eq_some_iff`), `BitVec`
  (`toBitVec_ofBitVec`, `ofBitVec_toBitVec`), and read-after-write for slices, bytes and lanes.

None of these is a `@[simp]` rewrite between a shift form and a division form, so `simp` cannot
loop between them; rewrite with them by name. Proofs are in
`Silmaril.Proofs.Prelude.PackedNat.Basic`.
-/

@[expose] public section

namespace Silmaril.PackedNat

open Silmaril.Proofs.Prelude.PackedNat in
section

/-! ## Raw operations: division/modulo/power views -/

theorem mask_eq (w : Nat) : mask w = 2 ^ w - 1 := Proofs.Prelude.PackedNat.mask_eq w

theorem slice_eq (v off w : Nat) : slice v off w = v / 2 ^ off % 2 ^ w :=
  Proofs.Prelude.PackedNat.slice_eq v off w

theorem testBit_slice (v off w i : Nat) :
    (slice v off w).testBit i = (decide (i < w) && v.testBit (off + i)) :=
  Proofs.Prelude.PackedNat.testBit_slice v off w i

theorem slice_lt (v off w : Nat) : slice v off w < 2 ^ w := land_mask_lt _ w

/-- A shift by a multiple of eight is a division by a power of `256`. -/
theorem shiftRight_mul_eight (v i : Nat) : Nat.shiftRight v (8 * i) = v / 256 ^ i :=
  Proofs.Prelude.PackedNat.shiftRight_mul_eight v i

/-- The byte slice at bit `8 * i` is digit `i` in base `256`. -/
theorem slice_byte (v i : Nat) : slice v (8 * i) 8 = v / 256 ^ i % 256 :=
  Proofs.Prelude.PackedNat.slice_byte v i

theorem toNat_byte (v i : Nat) : (byte v i).toNat = v / 256 ^ i % 256 :=
  Proofs.Prelude.PackedNat.toNat_byte v i

theorem toNat_byte_eq_slice (v i : Nat) : (byte v i).toNat = slice v (8 * i) 8 :=
  Proofs.Prelude.PackedNat.toNat_byte_eq_slice v i

theorem byte_eq_digit (v i : Nat) : byte v i = Base256.digit v i :=
  Proofs.Prelude.PackedNat.byte_eq_digit v i

theorem testBit_setSlice (v off w y j : Nat) :
    (setSlice v off w y).testBit j =
      if off ≤ j ∧ j < off + w then y.testBit (j - off) else v.testBit j :=
  Proofs.Prelude.PackedNat.testBit_setSlice v off w y j

/-- The xor update is the arithmetic splice: the bits below `off`, then `y`, then the bits
above `off + w`. -/
theorem setSlice_eq (v off w y : Nat) :
    setSlice v off w y = v % 2 ^ off + 2 ^ off * (y % 2 ^ w + 2 ^ w * (v / 2 ^ (off + w))) :=
  Proofs.Prelude.PackedNat.setSlice_eq v off w y

theorem setSlice_byte (v i : Nat) (b : UInt8) :
    setSlice v (8 * i) 8 b.toNat = Base256.setDigit v i b :=
  Proofs.Prelude.PackedNat.setSlice_byte v i b

theorem setSlice_lt' {v off w n : Nat} (hv : v < 2 ^ n) (h : off + w ≤ n) (y : Nat) :
    setSlice v off w y < 2 ^ n :=
  setSlice_lt hv h

theorem slice_setSlice_self (v off w y : Nat) : slice (setSlice v off w y) off w = y % 2 ^ w :=
  Proofs.Prelude.PackedNat.slice_setSlice_self v off w y

theorem slice_setSlice_of_disjoint (v : Nat) {off w off' w' : Nat} (y : Nat)
    (h : off' + w' ≤ off ∨ off + w ≤ off') :
    slice (setSlice v off w y) off' w' = slice v off' w' :=
  Proofs.Prelude.PackedNat.slice_setSlice_of_disjoint v y h

theorem setSlice_slice_self (v off w : Nat) : setSlice v off w (slice v off w) = v :=
  Proofs.Prelude.PackedNat.setSlice_slice_self v off w

/-- A slice of a slice is a slice. -/
theorem slice_slice {v off w off' w' : Nat} (h : off' + w' ≤ w) :
    slice (slice v off w) off' w' = slice v (off + off') w' :=
  Proofs.Prelude.PackedNat.slice_slice h

theorem slice_of_lt {v w : Nat} (h : v < 2 ^ w) : slice v 0 w = v :=
  Proofs.Prelude.PackedNat.slice_of_lt h

/-- Joining is addition: `a ||| b <<< lo = a + 2 ^ lo * b` when `a < 2 ^ lo`. -/
theorem lor_shiftLeft_eq {lo a : Nat} (ha : a < 2 ^ lo) (b : Nat) :
    Nat.lor a (Nat.shiftLeft b lo) = a + 2 ^ lo * b :=
  Proofs.Prelude.PackedNat.lor_shiftLeft_eq ha b

theorem slice_join_low {lo a : Nat} (ha : a < 2 ^ lo) (b : Nat) {off w : Nat}
    (h : off + w ≤ lo) : slice (Nat.lor a (Nat.shiftLeft b lo)) off w = slice a off w :=
  Proofs.Prelude.PackedNat.slice_join_low ha b h

theorem slice_join_high {lo a : Nat} (ha : a < 2 ^ lo) (b : Nat) {off w : Nat} (h : lo ≤ off) :
    slice (Nat.lor a (Nat.shiftLeft b lo)) off w = slice b (off - lo) w :=
  Proofs.Prelude.PackedNat.slice_join_high ha b h

end

/-! ## Bounded values -/

variable {bits : Nat}

@[ext] theorem ext {x y : PackedNat bits} (h : x.val = y.val) : x = y :=
  Proofs.Prelude.PackedNat.ext h

/-- The bound carried by every value. -/
theorem val_lt (x : PackedNat bits) : x.val < 2 ^ bits := x.isLt

/-- Width `0` has exactly one value, `0`. -/
theorem eq_zero_of_width_zero (x : PackedNat 0) : x = 0 :=
  ext (Nat.lt_one_iff.1 x.isLt)

theorem val_injective : Function.Injective (val : PackedNat bits → Nat) := fun _ _ => ext

@[simp] theorem val_zero : (zero : PackedNat bits).val = 0 := rfl

@[simp] theorem val_ofNatLt (n : Nat) (h : n < 2 ^ bits) : (ofNatLt n h).val = n := rfl

@[simp] theorem val_ofNatWrap (n : Nat) : (ofNatWrap n : PackedNat bits).val = n % 2 ^ bits :=
  Proofs.Prelude.PackedNat.val_ofNatWrap n

@[simp] theorem ofNatWrap_val (x : PackedNat bits) : ofNatWrap x.val = x :=
  Proofs.Prelude.PackedNat.ofNatWrap_val x

theorem ofNat?_eq_some_iff (n : Nat) (x : PackedNat bits) : ofNat? n = some x ↔ x.val = n :=
  Proofs.Prelude.PackedNat.ofNat?_eq_some_iff n x

theorem ofNat?_eq_none_iff (n : Nat) :
    (ofNat? n : Option (PackedNat bits)) = none ↔ 2 ^ bits ≤ n :=
  Proofs.Prelude.PackedNat.ofNat?_eq_none_iff n

@[simp] theorem ofNat?_val (x : PackedNat bits) : ofNat? x.val = some x :=
  (ofNat?_eq_some_iff _ _).2 rfl

@[simp] theorem toBitVec_ofBitVec (b : BitVec bits) : (ofBitVec b).toBitVec = b := rfl

@[simp] theorem ofBitVec_toBitVec (x : PackedNat bits) : ofBitVec x.toBitVec = x := rfl

@[simp] theorem toNat_toBitVec (x : PackedNat bits) : x.toBitVec.toNat = x.val := rfl

@[simp] theorem val_ofBitVec (b : BitVec bits) : (ofBitVec b).val = b.toNat := rfl

/-! ### Split and join -/

theorem val_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) :
    (join a b).val = a.val + 2 ^ lo * b.val :=
  Proofs.Prelude.PackedNat.val_join a b

theorem val_low (lo hi : Nat) (x : PackedNat (lo + hi)) : (low lo hi x).val = x.val % 2 ^ lo :=
  Proofs.Prelude.PackedNat.val_low lo hi x

theorem val_high (lo hi : Nat) (x : PackedNat (lo + hi)) : (high lo hi x).val = x.val / 2 ^ lo :=
  Proofs.Prelude.PackedNat.val_high lo hi x

@[simp] theorem low_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) :
    low lo hi (join a b) = a :=
  Proofs.Prelude.PackedNat.low_join a b

@[simp] theorem high_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) :
    high lo hi (join a b) = b :=
  Proofs.Prelude.PackedNat.high_join a b

@[simp] theorem join_low_high (lo hi : Nat) (x : PackedNat (lo + hi)) :
    join (low lo hi x) (high lo hi x) = x :=
  Proofs.Prelude.PackedNat.join_low_high lo hi x

@[simp] theorem split_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) :
    split lo hi (join a b) = (a, b) := by
  rw [split, low_join, high_join]

@[simp] theorem join_split (lo hi : Nat) (x : PackedNat (lo + hi)) :
    join (split lo hi x).1 (split lo hi x).2 = x :=
  join_low_high lo hi x

/-! ### Slices -/

theorem val_getSlice (x : PackedNat bits) (off w : Nat) :
    (x.getSlice off w).val = x.val / 2 ^ off % 2 ^ w :=
  Proofs.Prelude.PackedNat.val_getSlice x off w

theorem val_setSlice' (x : PackedNat bits) (off w y : Nat) (h : off + w ≤ bits) :
    (x.setSlice' off w y h).val = setSlice x.val off w y := rfl

@[simp] theorem getSlice_setSlice'_self (x : PackedNat bits) (off w y : Nat)
    (h : off + w ≤ bits) :
    (x.setSlice' off w y h).getSlice off w = ofNatWrap y :=
  Proofs.Prelude.PackedNat.getSlice_setSlice'_self x off w y h

theorem getSlice_setSlice'_of_disjoint (x : PackedNat bits) {off w off' w' : Nat} (y : Nat)
    (h : off + w ≤ bits) (hd : off' + w' ≤ off ∨ off + w ≤ off') :
    (x.setSlice' off w y h).getSlice off' w' = x.getSlice off' w' :=
  Proofs.Prelude.PackedNat.getSlice_setSlice'_of_disjoint x y h hd

@[simp] theorem setSlice'_getSlice_self (x : PackedNat bits) (off w : Nat)
    (h : off + w ≤ bits) :
    x.setSlice' off w (x.getSlice off w).val h = x :=
  ext (setSlice_slice_self _ _ _)

/-- On a join, a slice inside the low part reads the low part. -/
theorem getSlice_join_low {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) {off w : Nat}
    (h : off + w ≤ lo) : (join a b).getSlice off w = a.getSlice off w :=
  ext (slice_join_low a.isLt b.val h)

/-- On a join, a slice at or above `lo` reads the high part. -/
theorem getSlice_join_high {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) {off w : Nat}
    (h : lo ≤ off) : (join a b).getSlice off w = b.getSlice (off - lo) w :=
  ext (slice_join_high a.isLt b.val h)

/-! ### Bytes -/

theorem getByte_eq (x : PackedNat bits) (i : Nat) : x.getByte i = Base256.digit x.val i :=
  Proofs.Prelude.PackedNat.getByte_eq x i

theorem toNat_getByte (x : PackedNat bits) (i : Nat) :
    (x.getByte i).toNat = x.val / 256 ^ i % 256 :=
  Proofs.Prelude.PackedNat.toNat_getByte x i

theorem val_setByte (x : PackedNat bits) (i : Fin (bits / 8)) (b : UInt8) :
    (x.setByte i b).val = Base256.setDigit x.val i b :=
  Proofs.Prelude.PackedNat.val_setByte x i b

@[simp] theorem getByte_setByte_self (x : PackedNat bits) (i : Fin (bits / 8)) (b : UInt8) :
    (x.setByte i b).getByte i = b :=
  Proofs.Prelude.PackedNat.getByte_setByte_self x i b

theorem getByte_setByte_of_ne (x : PackedNat bits) {i : Fin (bits / 8)} {j : Nat}
    (h : i.val ≠ j) (b : UInt8) : (x.setByte i b).getByte j = x.getByte j :=
  Proofs.Prelude.PackedNat.getByte_setByte_of_ne x h b

/-- Bytes at and above `bits / 8` (for `bits` a multiple of eight) are zero. -/
theorem getByte_eq_zero (x : PackedNat bits) {i : Nat} (h : bits ≤ 8 * i) : x.getByte i = 0 :=
  Proofs.Prelude.PackedNat.byte_eq_zero x.isLt h

/-- Two values with the same bytes are equal. -/
theorem ext_getByte {x y : PackedNat bits} (h : ∀ i, x.getByte i = y.getByte i) : x = y :=
  Proofs.Prelude.PackedNat.ext_getByte h

/-- The bytes of a join, for a byte-aligned low part. -/
theorem getByte_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (h8 : lo % 8 = 0)
    (i : Nat) :
    (join a b).getByte i = if i < lo / 8 then a.getByte i else b.getByte (i - lo / 8) :=
  Proofs.Prelude.PackedNat.getByte_join a b h8 i

/-- Updating a byte of the low part of a join updates the low part. -/
theorem setByte_join_low {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (h8 : lo % 8 = 0)
    (i : Fin ((lo + hi) / 8)) (h : i.val < lo / 8) (v : UInt8) :
    (join a b).setByte i v = join (a.setByte ⟨i.val, h⟩ v) b :=
  Proofs.Prelude.PackedNat.setByte_join_low a b h8 i h v

/-- Updating a byte of the high part of a join updates the high part. -/
theorem setByte_join_high {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (h8 : lo % 8 = 0)
    (i : Fin ((lo + hi) / 8)) (h : lo / 8 ≤ i.val) (v : UInt8) :
    (join a b).setByte i v = join a (b.setByte ⟨i.val - lo / 8, by have := i.isLt; omega⟩ v) :=
  Proofs.Prelude.PackedNat.setByte_join_high a b h8 i h v

/-- Bytes of the low part (byte-aligned `lo`). -/
theorem getByte_low (lo hi : Nat) (x : PackedNat (lo + hi)) (h8 : lo % 8 = 0) {i : Nat}
    (h : i < lo / 8) : (low lo hi x).getByte i = x.getByte i := by
  conv => rhs; rw [← join_low_high lo hi x, getByte_join _ _ h8, ite_eq_left h]

/-- Bytes of the high part (byte-aligned `lo`). -/
theorem getByte_high (lo hi : Nat) (x : PackedNat (lo + hi)) (h8 : lo % 8 = 0) (i : Nat) :
    (high lo hi x).getByte i = x.getByte (lo / 8 + i) := by
  conv => rhs; rw [← join_low_high lo hi x, getByte_join _ _ h8, ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

/-! ### Lanes -/

theorem val_getLane (w : Nat) (x : PackedNat bits) (i : Nat) :
    (x.getLane w i).val = x.val / 2 ^ (w * i) % 2 ^ w :=
  val_getSlice x _ _

@[simp] theorem getLane_setLane_self (w : Nat) (x : PackedNat bits) (i : Fin (bits / w))
    (y : Nat) :
    (x.setLane w i y).getLane w i = ofNatWrap y :=
  Proofs.Prelude.PackedNat.getLane_setLane_self w x i y

theorem getLane_setLane_of_ne (w : Nat) (x : PackedNat bits) {i : Fin (bits / w)} {j : Nat}
    (h : i.val ≠ j) (y : Nat) : (x.setLane w i y).getLane w j = x.getLane w j :=
  Proofs.Prelude.PackedNat.getLane_setLane_of_ne w x h y

/-- Byte `j` of lane `i` (of a width `8 * k`) is byte `k * i + j` of the whole value. -/
theorem getByte_getLane (k : Nat) (x : PackedNat bits) (i : Nat) {j : Nat} (hj : j < k) :
    (x.getLane (8 * k) i).getByte j = x.getByte (k * i + j) := by
  rw [← UInt8.toNat_inj, getByte, getByte, toNat_byte_eq_slice, toNat_byte_eq_slice, getLane,
    getSlice, slice_slice (by omega), Nat.mul_add, ← Nat.mul_assoc]

/-! ### Bitwise operations -/

@[simp] theorem val_and (x y : PackedNat bits) : (x &&& y).val = x.val &&& y.val := rfl
@[simp] theorem val_or (x y : PackedNat bits) : (x ||| y).val = x.val ||| y.val := rfl
@[simp] theorem val_xor (x y : PackedNat bits) : (x ^^^ y).val = x.val ^^^ y.val := rfl

theorem val_not (x : PackedNat bits) : (~~~x).val = 2 ^ bits - 1 - x.val :=
  Proofs.Prelude.PackedNat.val_not x

theorem val_shiftRight (x : PackedNat bits) (n : Nat) : (x >>> n).val = x.val / 2 ^ n :=
  Proofs.Prelude.PackedNat.val_shiftRight x n

theorem val_shiftLeft (x : PackedNat bits) (n : Nat) :
    (x <<< n).val = x.val * 2 ^ n % 2 ^ bits :=
  Proofs.Prelude.PackedNat.val_shiftLeft x n

theorem toBitVec_and (x y : PackedNat bits) : (x &&& y).toBitVec = x.toBitVec &&& y.toBitVec := rfl
theorem toBitVec_or (x y : PackedNat bits) : (x ||| y).toBitVec = x.toBitVec ||| y.toBitVec := rfl
theorem toBitVec_xor (x y : PackedNat bits) : (x ^^^ y).toBitVec = x.toBitVec ^^^ y.toBitVec :=
  rfl

/-! ### Zero -/

@[simp] theorem val_zero' : (0 : PackedNat bits).val = 0 := rfl

theorem zero_eq_zero : (zero : PackedNat bits) = 0 := rfl

@[simp] theorem getByte_zero (i : Nat) : (0 : PackedNat bits).getByte i = 0 :=
  Proofs.Prelude.PackedNat.getByte_zero i

@[simp] theorem getSlice_zero (off w : Nat) : (0 : PackedNat bits).getSlice off w = 0 :=
  ext (Proofs.Prelude.PackedNat.slice_zero off w)

@[simp] theorem join_zero_zero {lo hi : Nat} : join (0 : PackedNat lo) (0 : PackedNat hi) = 0 :=
  ext (by rw [val_join]; rfl)

@[simp] theorem low_zero (lo hi : Nat) : low lo hi 0 = 0 := by
  rw [← join_zero_zero (lo := lo) (hi := hi), low_join]

@[simp] theorem high_zero (lo hi : Nat) : high lo hi 0 = 0 := by
  rw [← join_zero_zero (lo := lo) (hi := hi), high_join]

@[simp] theorem split_zero (lo hi : Nat) : split lo hi 0 = (0, 0) := by
  rw [split, low_zero, high_zero]

/-! ### Exclusive or -/

@[simp] theorem xor_self (x : PackedNat bits) : x ^^^ x = 0 := ext (Nat.xor_self _)
@[simp] theorem xor_zero (x : PackedNat bits) : x ^^^ 0 = x := ext (Nat.xor_zero _)
@[simp] theorem zero_xor (x : PackedNat bits) : 0 ^^^ x = x := ext (Nat.zero_xor _)
theorem xor_comm (x y : PackedNat bits) : x ^^^ y = y ^^^ x := ext (Nat.xor_comm _ _)
theorem xor_assoc (x y z : PackedNat bits) : x ^^^ y ^^^ z = x ^^^ (y ^^^ z) :=
  ext (Nat.xor_assoc _ _ _)

/-- Cancellation: xoring twice with `y` gives back `x`. -/
@[simp] theorem xor_xor_cancel_right (x y : PackedNat bits) : x ^^^ y ^^^ y = x := by
  rw [xor_assoc, xor_self, xor_zero]

@[simp] theorem xor_xor_cancel_left (x y : PackedNat bits) : x ^^^ (x ^^^ y) = y := by
  rw [← xor_assoc, xor_self, zero_xor]

theorem xor_left_inj {x y : PackedNat bits} (z : PackedNat bits) : x ^^^ z = y ^^^ z ↔ x = y :=
  ⟨fun h => by rw [← xor_xor_cancel_right x z, h, xor_xor_cancel_right], fun h => h ▸ rfl⟩

theorem xor_right_inj {y z : PackedNat bits} (x : PackedNat bits) : x ^^^ y = x ^^^ z ↔ y = z :=
  ⟨fun h => by rw [← xor_xor_cancel_left x y, h, xor_xor_cancel_left], fun h => h ▸ rfl⟩

theorem xor_eq_zero_iff (x y : PackedNat bits) : x ^^^ y = 0 ↔ x = y := by
  rw [← xor_self y, xor_left_inj]

theorem getByte_xor (x y : PackedNat bits) (i : Nat) :
    (x ^^^ y).getByte i = x.getByte i ^^^ y.getByte i :=
  Proofs.Prelude.PackedNat.getByte_xor x y i

theorem getSlice_xor (x y : PackedNat bits) (off w : Nat) :
    (x ^^^ y).getSlice off w = x.getSlice off w ^^^ y.getSlice off w :=
  ext (Proofs.Prelude.PackedNat.slice_xor _ _ _ _)

theorem getLane_xor (w : Nat) (x y : PackedNat bits) (i : Nat) :
    (x ^^^ y).getLane w i = x.getLane w i ^^^ y.getLane w i :=
  getSlice_xor x y _ _

/-- Exclusive or commutes with joining: it acts on the halves separately. -/
theorem join_xor {lo hi : Nat} (a c : PackedNat lo) (b d : PackedNat hi) :
    join a b ^^^ join c d = join (a ^^^ c) (b ^^^ d) :=
  Proofs.Prelude.PackedNat.join_xor a c b d

theorem low_xor (lo hi : Nat) (x y : PackedNat (lo + hi)) :
    low lo hi (x ^^^ y) = low lo hi x ^^^ low lo hi y := by
  conv => lhs; rw [← join_low_high lo hi x, ← join_low_high lo hi y, join_xor, low_join]

theorem high_xor (lo hi : Nat) (x y : PackedNat (lo + hi)) :
    high lo hi (x ^^^ y) = high lo hi x ^^^ high lo hi y := by
  conv => lhs; rw [← join_low_high lo hi x, ← join_low_high lo hi y, join_xor, high_join]

theorem split_xor (lo hi : Nat) (x y : PackedNat (lo + hi)) :
    split lo hi (x ^^^ y) = ((split lo hi x).1 ^^^ (split lo hi y).1,
      (split lo hi x).2 ^^^ (split lo hi y).2) := by
  rw [split, split, split, low_xor, high_xor]

/-! ### Order -/

theorem le_iff (x y : PackedNat bits) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
theorem lt_iff (x y : PackedNat bits) : x < y ↔ x.val < y.val := Iff.rfl
theorem compare_eq (x y : PackedNat bits) : compare x y = compare x.val y.val := rfl

end Silmaril.PackedNat

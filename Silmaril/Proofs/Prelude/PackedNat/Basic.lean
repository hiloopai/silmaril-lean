module

public import Silmaril.Prelude.PackedNat.Defs
public import Silmaril.Prelude.Sector.Digits.Defs
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.BitVec.Lemmas

/-! Proofs for `Silmaril.Prelude.PackedNat.Thms`.

Every law about the shift/mask forms is proved bit by bit (`Nat.eq_of_testBit_eq`) and then
turned into its division/modulo/power view with the core rewrites `Nat.shiftRight_eq_div_pow`,
`Nat.shiftLeft_eq` and `Nat.and_two_pow_sub_one_eq_mod`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.PackedNat

open Silmaril Silmaril.PackedNat

/-! ## Raw operations -/

theorem mask_eq (w : Nat) : mask w = 2 ^ w - 1 := by
  show 1 <<< w - 1 = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem testBit_mask (w i : Nat) : (mask w).testBit i = decide (i < w) := by
  rw [mask_eq, Nat.testBit_two_pow_sub_one]

theorem slice_eq (v off w : Nat) : slice v off w = v / 2 ^ off % 2 ^ w := by
  show v >>> off &&& mask w = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem testBit_slice (v off w i : Nat) :
    (slice v off w).testBit i = (decide (i < w) && v.testBit (off + i)) := by
  rw [slice_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i off]

theorem slice_lt (v off w : Nat) : slice v off w < 2 ^ w := land_mask_lt _ w

theorem two_pow_mul_eight (i : Nat) : 2 ^ (8 * i) = 256 ^ i := by
  rw [Nat.pow_mul]

theorem shiftRight_mul_eight (v i : Nat) : Nat.shiftRight v (8 * i) = v / 256 ^ i := by
  show v >>> (8 * i) = _
  rw [Nat.shiftRight_eq_div_pow, two_pow_mul_eight]

theorem slice_byte (v i : Nat) : slice v (8 * i) 8 = v / 256 ^ i % 256 := by
  rw [slice_eq, two_pow_mul_eight]

theorem byte_eq_ofNat_slice (v i : Nat) : byte v i = UInt8.ofNat (slice v (8 * i) 8) := rfl

theorem toNat_byte (v i : Nat) : (byte v i).toNat = v / 256 ^ i % 256 := by
  rw [byte_eq_ofNat_slice, UInt8.toNat_ofNat', slice_byte, Nat.mod_mod]

theorem toNat_byte_eq_slice (v i : Nat) : (byte v i).toNat = slice v (8 * i) 8 := by
  rw [toNat_byte, slice_byte]

theorem byte_eq_digit (v i : Nat) : byte v i = Base256.digit v i := by
  rw [Base256.digit, ← UInt8.toNat_inj, toNat_byte, UInt8.toNat_ofNat']

theorem testBit_setSlice (v off w y j : Nat) :
    (setSlice v off w y).testBit j =
      if off ≤ j ∧ j < off + w then y.testBit (j - off) else v.testBit j := by
  show (v ^^^ (((v >>> off ^^^ y) &&& mask w) <<< off)).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, testBit_mask]
  by_cases h1 : off ≤ j
  · by_cases h2 : j < off + w
    · rw [ite_eq_left ⟨h1, h2⟩, show off + (j - off) = j by omega]
      simp [h1, show j - off < w by omega]
    · rw [ite_eq_right (fun h => h2 h.2)]
      simp [show ¬ j - off < w by omega]
  · rw [ite_eq_right (fun h => h1 h.1)]
    simp [h1]

theorem setSlice_eq (v off w y : Nat) :
    setSlice v off w y = v % 2 ^ off + 2 ^ off * (y % 2 ^ w + 2 ^ w * (v / 2 ^ (off + w))) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_setSlice, Nat.add_comm (v % 2 ^ off),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos off))]
  by_cases h1 : j < off
  · rw [ite_eq_right (by omega), ite_eq_left h1, Nat.testBit_mod_two_pow]; simp [h1]
  · rw [ite_eq_right h1, Nat.add_comm (y % 2 ^ w),
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos w))]
    by_cases h2 : j < off + w
    · rw [ite_eq_left ⟨by omega, h2⟩, ite_eq_left (by omega), Nat.testBit_mod_two_pow]
      simp [show j - off < w by omega]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.testBit_div_two_pow]
      congr 1; omega

theorem slice_setSlice_self (v off w y : Nat) : slice (setSlice v off w y) off w = y % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slice, testBit_setSlice, Nat.testBit_mod_two_pow]
  by_cases h : i < w
  · rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · simp [h]

theorem slice_setSlice_of_disjoint (v : Nat) {off w off' w' : Nat} (y : Nat)
    (h : off' + w' ≤ off ∨ off + w ≤ off') :
    slice (setSlice v off w y) off' w' = slice v off' w' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slice, testBit_slice, testBit_setSlice]
  by_cases hi : i < w'
  · rw [ite_eq_right (by omega)]
  · simp [hi]

theorem setSlice_slice_self (v off w : Nat) : setSlice v off w (slice v off w) = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_setSlice]
  split
  · rename_i h; rw [testBit_slice, decide_eq_true (by omega : j - off < w), Bool.true_and,
      Nat.add_sub_cancel' h.1]
  · rfl

theorem setSlice_byte (v i : Nat) (b : UInt8) :
    setSlice v (8 * i) 8 b.toNat = Base256.setDigit v i b := by
  rw [setSlice_eq, Base256.setDigit, two_pow_mul_eight, Nat.mod_eq_of_lt b.toNat_lt,
    show 8 * i + 8 = 8 * (i + 1) by omega, two_pow_mul_eight]

theorem slice_slice {v off w off' w' : Nat} (h : off' + w' ≤ w) :
    slice (slice v off w) off' w' = slice v (off + off') w' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slice, testBit_slice, testBit_slice]
  by_cases hi : i < w'
  · simp [hi, show off' + i < w by omega, Nat.add_assoc]
  · simp [hi]

theorem slice_zero_eq_mod (v w : Nat) : slice v 0 w = v % 2 ^ w := by
  rw [slice_eq, Nat.pow_zero, Nat.div_one]

theorem slice_of_lt {v w : Nat} (h : v < 2 ^ w) : slice v 0 w = v := by
  rw [slice_zero_eq_mod, Nat.mod_eq_of_lt h]

/-! ## Joining -/

theorem lor_shiftLeft_eq {lo a : Nat} (ha : a < 2 ^ lo) (b : Nat) :
    Nat.lor a (Nat.shiftLeft b lo) = a + 2 ^ lo * b := by
  show a ||| b <<< lo = _
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.add_comm]

theorem testBit_join {lo a : Nat} (ha : a < 2 ^ lo) (b j : Nat) :
    (Nat.lor a (Nat.shiftLeft b lo)).testBit j = if j < lo then a.testBit j else b.testBit (j - lo) := by
  rw [lor_shiftLeft_eq ha, Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]

theorem slice_join_low {lo a : Nat} (ha : a < 2 ^ lo) (b : Nat) {off w : Nat} (h : off + w ≤ lo) :
    slice (Nat.lor a (Nat.shiftLeft b lo)) off w = slice a off w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slice, testBit_slice, testBit_join ha]
  by_cases hi : i < w
  · rw [ite_eq_left (by omega)]
  · simp [hi]

theorem slice_join_high {lo a : Nat} (ha : a < 2 ^ lo) (b : Nat) {off w : Nat} (h : lo ≤ off) :
    slice (Nat.lor a (Nat.shiftLeft b lo)) off w = slice b (off - lo) w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slice, testBit_slice, testBit_join ha]
  by_cases hi : i < w
  · rw [ite_eq_right (by omega), show off + i - lo = off - lo + i by omega]
  · simp [hi]

/-! ## Bounded values -/

variable {bits : Nat}

theorem ext {x y : PackedNat bits} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem val_ofNatWrap (n : Nat) : (ofNatWrap n : PackedNat bits).val = n % 2 ^ bits := by
  show n &&& mask bits = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem ofNatWrap_val (x : PackedNat bits) : ofNatWrap x.val = x :=
  ext (by rw [val_ofNatWrap, Nat.mod_eq_of_lt x.isLt])

theorem shiftRight_eq_zero_iff (n : Nat) : Nat.shiftRight n bits = 0 ↔ n < 2 ^ bits := by
  show n >>> bits = 0 ↔ _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos bits)]

theorem ofNat?_eq_some_iff (n : Nat) (x : PackedNat bits) : ofNat? n = some x ↔ x.val = n := by
  unfold ofNat?
  split
  · exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  · rename_i h
    exact ⟨nofun, fun e => absurd ((shiftRight_eq_zero_iff n).2 (e ▸ x.isLt)) h⟩

theorem ofNat?_eq_none_iff (n : Nat) : (ofNat? n : Option (PackedNat bits)) = none ↔ 2 ^ bits ≤ n := by
  unfold ofNat?
  split
  · rename_i h; exact ⟨nofun, fun e => absurd ((shiftRight_eq_zero_iff n).1 h) (Nat.not_lt.2 e)⟩
  · rename_i h; exact ⟨fun _ => Nat.not_lt.1 (fun e => h ((shiftRight_eq_zero_iff n).2 e)), fun _ => rfl⟩

theorem val_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) :
    (join a b).val = a.val + 2 ^ lo * b.val :=
  lor_shiftLeft_eq a.isLt b.val

theorem val_low (lo hi : Nat) (x : PackedNat (lo + hi)) : (low lo hi x).val = x.val % 2 ^ lo := by
  show x.val &&& mask lo = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem val_high (lo hi : Nat) (x : PackedNat (lo + hi)) : (high lo hi x).val = x.val / 2 ^ lo :=
  Nat.shiftRight_eq_div_pow _ _

theorem low_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) : low lo hi (join a b) = a :=
  ext (by
    rw [val_low, val_join, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt])

theorem high_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) : high lo hi (join a b) = b :=
  ext (by
    rw [val_high, val_join, Nat.add_mul_div_left _ _ (Nat.two_pow_pos lo),
      Nat.div_eq_of_lt a.isLt, Nat.zero_add])

theorem join_low_high (lo hi : Nat) (x : PackedNat (lo + hi)) : join (low lo hi x) (high lo hi x) = x :=
  ext (by rw [val_join, val_low, val_high, Nat.mod_add_div])

theorem val_getSlice (x : PackedNat bits) (off w : Nat) :
    (x.getSlice off w).val = x.val / 2 ^ off % 2 ^ w :=
  slice_eq _ _ _

theorem val_setSlice' (x : PackedNat bits) (off w y : Nat) (h : off + w ≤ bits) :
    (x.setSlice' off w y h).val = setSlice x.val off w y := rfl

theorem getSlice_setSlice'_self (x : PackedNat bits) (off w y : Nat) (h : off + w ≤ bits) :
    (x.setSlice' off w y h).getSlice off w = ofNatWrap y :=
  ext (by rw [val_ofNatWrap]; exact slice_setSlice_self _ _ _ _)

theorem getSlice_setSlice'_of_disjoint (x : PackedNat bits) {off w off' w' : Nat} (y : Nat)
    (h : off + w ≤ bits) (hd : off' + w' ≤ off ∨ off + w ≤ off') :
    (x.setSlice' off w y h).getSlice off' w' = x.getSlice off' w' :=
  ext (slice_setSlice_of_disjoint _ _ hd)

theorem getByte_eq (x : PackedNat bits) (i : Nat) : x.getByte i = Base256.digit x.val i :=
  byte_eq_digit _ _

theorem toNat_getByte (x : PackedNat bits) (i : Nat) : (x.getByte i).toNat = x.val / 256 ^ i % 256 :=
  toNat_byte _ _

theorem val_setByte (x : PackedNat bits) (i : Fin (bits / 8)) (b : UInt8) :
    (x.setByte i b).val = Base256.setDigit x.val i b :=
  setSlice_byte _ _ _

theorem byte_setSlice_self (v i : Nat) (b : UInt8) : byte (setSlice v (8 * i) 8 b.toNat) i = b := by
  rw [← UInt8.toNat_inj, toNat_byte_eq_slice, slice_setSlice_self, Nat.mod_eq_of_lt b.toNat_lt]

theorem byte_setSlice_of_ne (v : Nat) {i j : Nat} (h : i ≠ j) (b : UInt8) :
    byte (setSlice v (8 * i) 8 b.toNat) j = byte v j := by
  rw [← UInt8.toNat_inj, toNat_byte_eq_slice, toNat_byte_eq_slice,
    slice_setSlice_of_disjoint _ _ (by omega)]

theorem getByte_setByte_self (x : PackedNat bits) (i : Fin (bits / 8)) (b : UInt8) :
    (x.setByte i b).getByte i = b :=
  byte_setSlice_self _ _ _

theorem getByte_setByte_of_ne (x : PackedNat bits) {i : Fin (bits / 8)} {j : Nat} (h : i.val ≠ j)
    (b : UInt8) : (x.setByte i b).getByte j = x.getByte j :=
  byte_setSlice_of_ne _ h _

theorem testBit_eq_byte (v j : Nat) : v.testBit j = (byte v (j / 8)).toNat.testBit (j % 8) := by
  rw [toNat_byte_eq_slice, testBit_slice, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    Nat.div_add_mod]

theorem ext_getByte {x y : PackedNat bits} (h : ∀ i, x.getByte i = y.getByte i) : x = y :=
  ext (Nat.eq_of_testBit_eq fun j => by
    rw [testBit_eq_byte x.val j, testBit_eq_byte y.val j]
    exact congrArg (fun b : UInt8 => b.toNat.testBit (j % 8)) (h (j / 8)))

theorem byte_eq_zero {v : Nat} (hv : v < 2 ^ bits) {i : Nat} (hi : bits ≤ 8 * i) : byte v i = 0 := by
  rw [← UInt8.toNat_inj, toNat_byte_eq_slice, slice_eq, Nat.div_eq_of_lt
    (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))]; rfl

theorem getByte_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (h8 : lo % 8 = 0) (i : Nat) :
    (join a b).getByte i = if i < lo / 8 then a.getByte i else b.getByte (i - lo / 8) := by
  show byte (Nat.lor a.val (Nat.shiftLeft b.val lo)) i = _
  rw [← UInt8.toNat_inj]
  split
  · rw [toNat_byte_eq_slice, slice_join_low a.isLt _ (by omega)]
    exact (toNat_byte_eq_slice _ _).symm
  · rw [toNat_byte_eq_slice, slice_join_high a.isLt _ (by omega),
      show 8 * i - lo = 8 * (i - lo / 8) by omega]
    exact (toNat_byte_eq_slice _ _).symm

theorem getLane_setLane_self (w : Nat) (x : PackedNat bits) (i : Fin (bits / w)) (y : Nat) :
    (x.setLane w i y).getLane w i = ofNatWrap y :=
  getSlice_setSlice'_self _ _ _ _ _

theorem getLane_setLane_of_ne (w : Nat) (x : PackedNat bits) {i : Fin (bits / w)} {j : Nat}
    (h : i.val ≠ j) (y : Nat) : (x.setLane w i y).getLane w j = x.getLane w j := by
  apply getSlice_setSlice'_of_disjoint
  rcases Nat.lt_or_gt_of_ne h with h | h
  · right; have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; exact this
  · left; have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; exact this

theorem val_not (x : PackedNat bits) : x.not.val = 2 ^ bits - 1 - x.val := by
  have e := @BitVec.toNat_not bits x.toBitVec
  rw [BitVec.not_def, BitVec.toNat_xor, BitVec.toNat_allOnes] at e
  show x.val ^^^ mask bits = _
  rw [mask_eq, Nat.xor_comm]; exact e

theorem val_shiftLeft (x : PackedNat bits) (n : Nat) : (x.shiftLeft n).val = x.val * 2 ^ n % 2 ^ bits := by
  show x.val <<< n &&& mask bits = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]

theorem val_shiftRight (x : PackedNat bits) (n : Nat) : (x.shiftRight n).val = x.val / 2 ^ n :=
  Nat.shiftRight_eq_div_pow _ _

theorem toBitVec_ofBitVec (b : BitVec bits) : (ofBitVec b).toBitVec = b := rfl

theorem ofBitVec_toBitVec (x : PackedNat bits) : ofBitVec x.toBitVec = x := rfl

theorem toNat_toBitVec (x : PackedNat bits) : x.toBitVec.toNat = x.val := rfl

/-! ## Zero and exclusive or -/

theorem slice_zero (off w : Nat) : slice 0 off w = 0 := by
  rw [slice_eq, Nat.zero_div, Nat.zero_mod]

theorem slice_xor (a b off w : Nat) : slice (a ^^^ b) off w = slice a off w ^^^ slice b off w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_slice, testBit_slice, testBit_slice, Nat.testBit_xor]
  cases decide (i < w) <;> simp

theorem getByte_zero (i : Nat) : (0 : PackedNat bits).getByte i = 0 := by
  rw [← UInt8.toNat_inj, getByte, toNat_byte_eq_slice]; exact slice_zero _ _

theorem getByte_xor (x y : PackedNat bits) (i : Nat) :
    (x ^^^ y).getByte i = x.getByte i ^^^ y.getByte i := by
  rw [← UInt8.toNat_inj, UInt8.toNat_xor, getByte, getByte, getByte, toNat_byte_eq_slice,
    toNat_byte_eq_slice, toNat_byte_eq_slice]
  exact slice_xor _ _ _ _

theorem join_xor {lo hi : Nat} (a c : PackedNat lo) (b d : PackedNat hi) :
    join a b ^^^ join c d = join (a ^^^ c) (b ^^^ d) := by
  apply ext
  apply Nat.eq_of_testBit_eq
  intro j
  show (Nat.lor a.val (Nat.shiftLeft b.val lo) ^^^ Nat.lor c.val (Nat.shiftLeft d.val lo)).testBit j
    = (Nat.lor (a.val ^^^ c.val) (Nat.shiftLeft (b.val ^^^ d.val) lo)).testBit j
  rw [Nat.testBit_xor, testBit_join a.isLt, testBit_join c.isLt,
    testBit_join (Nat.xor_lt_two_pow a.isLt c.isLt)]
  split <;> rw [Nat.testBit_xor]

/-! ## Byte updates of a join -/

theorem setByte_join_low {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (h8 : lo % 8 = 0)
    (i : Fin ((lo + hi) / 8)) (h : i.val < lo / 8) (v : UInt8) :
    (join a b).setByte i v = join (a.setByte ⟨i.val, h⟩ v) b :=
  ext_getByte fun j => by
    rw [getByte_join _ _ h8]
    by_cases hij : i.val = j
    · subst hij; rw [getByte_setByte_self, ite_eq_left h, getByte_setByte_self]
    · rw [getByte_setByte_of_ne _ hij, getByte_join _ _ h8]
      split
      · rw [getByte_setByte_of_ne _ (i := ⟨i.val, h⟩) hij]
      · rfl

theorem setByte_join_high {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (h8 : lo % 8 = 0)
    (i : Fin ((lo + hi) / 8)) (h : lo / 8 ≤ i.val) (v : UInt8) :
    (join a b).setByte i v = join a (b.setByte ⟨i.val - lo / 8, by have := i.isLt; omega⟩ v) :=
  ext_getByte fun j => by
    rw [getByte_join _ _ h8]
    by_cases hij : i.val = j
    · subst hij; rw [getByte_setByte_self, ite_eq_right (by omega), getByte_setByte_self]
    · rw [getByte_setByte_of_ne _ hij, getByte_join _ _ h8]
      split
      · rfl
      · rw [getByte_setByte_of_ne _ (i := ⟨i.val - lo / 8, _⟩) (by simp only; omega)]

end Silmaril.Proofs.Prelude.PackedNat

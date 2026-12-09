module

public import Silmaril.Prelude.CacheLine.Defs
public import Silmaril.Prelude.Sector.Digits.Thms

/-! # Cache lines: lanes and whole-value operations (proofs)

Everything is proved bit by bit (`Nat.testBit`): lane `i` of width `w` is bits `[w i, w i + w)`,
and lane boundaries come from `w ∣ 512`.
-/

set_option exponentiation.threshold 512

@[expose] public section

namespace Silmaril.Proofs.Prelude.CacheLine

open Silmaril Silmaril.CacheLine

/-! ## Lane geometry -/

theorem count_mul (W : LaneWidth) : W.bits * W.count = 512 := Nat.mul_div_cancel' W.dvd

theorem lane_end (W : LaneWidth) (i : Fin W.count) : W.bits * i.val + W.bits ≤ 512 := by
  have h := i.isLt
  have : W.bits * (i.val + 1) ≤ W.bits * W.count := Nat.mul_le_mul_left _ h
  rw [count_mul, Nat.mul_succ] at this; exact this

theorem div_lane {w k j : Nat} (hw : 0 < w) (hj : j < w) : (w * k + j) / w = k := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem mod_lane {w k j : Nat} (hj : j < w) : (w * k + j) % w = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Two lanes overlap only if they are the same lane. -/
theorem lane_unique {w i k j : Nat} (_hw : 0 < w) (hj : j < w) (h1 : w * i ≤ w * k + j)
    (h2 : w * k + j < w * i + w) : i = k := by
  have a : w * i < w * (k + 1) := by rw [Nat.mul_succ]; omega
  have b : w * k < w * (i + 1) := by rw [Nat.mul_succ]; omega
  have := Nat.lt_of_mul_lt_mul_left a
  have := Nat.lt_of_mul_lt_mul_left b
  omega

/-! ## `getLane` -/

theorem toNat_getLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) :
    (getLane W l i).toNat = (l.val >>> (W.bits * i.val)) % 2 ^ W.bits := by
  simp only [getLane, BitVec.toNat_ofNat]; rfl

theorem testBit_getLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (j : Nat) :
    (getLane W l i).toNat.testBit j = (decide (j < W.bits) && l.val.testBit (W.bits * i.val + j)) := by
  rw [toNat_getLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_bv {w : Nat} (x : BitVec w) {j : Nat} (h : w ≤ j) : x.toNat.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

theorem testBit_val (l : CacheLine) {b : Nat} (h : 512 ≤ b) : l.val.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l.isLt (Nat.pow_le_pow_right (by decide) h))

/-- Lanes determine the cache line. -/
theorem ext_lane (W : LaneWidth) {a b : CacheLine} (h : ∀ i, getLane W a i = getLane W b i) : a = b := by
  have hw := W.pos
  cases a with | mk av ah => cases b with | mk bv bh =>
  congr 1
  apply Nat.eq_of_testBit_eq; intro n
  by_cases hn : n < 512
  · have hi : n / W.bits < W.count := by
      rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm, count_mul]; exact hn
    have e := congrArg (fun x : BitVec W.bits => x.toNat.testBit (n % W.bits)) (h ⟨n / W.bits, hi⟩)
    simp only [testBit_getLane, Nat.mod_lt _ hw, decide_true, Bool.true_and] at e
    rwa [Nat.div_add_mod] at e
  · rw [testBit_val ⟨av, ah⟩ (by omega), testBit_val ⟨bv, bh⟩ (by omega)]

/-! ## `setLane` -/

theorem testBit_setLane_raw (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x : BitVec W.bits) (b : Nat) :
    (Nat.xor l.val (Nat.shiftLeft (Nat.xor (Nat.land (Nat.shiftRight l.val (Nat.mul W.bits i.val))
      (Nat.sub (2 ^ W.bits) 1)) x.toNat) (Nat.mul W.bits i.val))).testBit b =
      if W.bits * i.val ≤ b ∧ b < W.bits * i.val + W.bits then x.toNat.testBit (b - W.bits * i.val)
      else l.val.testBit b := by
  show (l.val ^^^ ((((l.val >>> (W.bits * i.val)) &&& (2 ^ W.bits - 1)) ^^^ x.toNat) <<< (W.bits * i.val))).testBit b = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : W.bits * i.val ≤ b
  · by_cases h2 : b < W.bits * i.val + W.bits
    · simp only [h1, h2, and_self, ite_true, decide_true, Bool.true_and,
        show b - W.bits * i.val < W.bits by omega, show W.bits * i.val + (b - W.bits * i.val) = b by omega]
      cases l.val.testBit b <;> simp
    · simp [h1, h2, show ¬ b - W.bits * i.val < W.bits by omega,
        testBit_bv x (show W.bits ≤ b - W.bits * i.val by omega)]
  · simp [h1]

theorem setLane_val (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x : BitVec W.bits) :
    (setLane W l i x).val = Nat.xor l.val (Nat.shiftLeft (Nat.xor (Nat.land (Nat.shiftRight l.val
      (Nat.mul W.bits i.val)) (Nat.sub (2 ^ W.bits) 1)) x.toNat) (Nat.mul W.bits i.val)) := by
  show _ % 2 ^ 512 = _
  apply Nat.mod_eq_of_lt
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  rw [testBit_setLane_raw]
  have := lane_end W i
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), testBit_val l hb]

theorem testBit_setLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x : BitVec W.bits) (b : Nat) :
    (setLane W l i x).val.testBit b =
      if W.bits * i.val ≤ b ∧ b < W.bits * i.val + W.bits then x.toNat.testBit (b - W.bits * i.val)
      else l.val.testBit b := by
  rw [setLane_val, testBit_setLane_raw]

theorem getLane_setLane_self (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x : BitVec W.bits) :
    getLane W (setLane W l i x) i = x := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getLane, testBit_setLane]
  by_cases hj : j < W.bits
  · simp [hj, show W.bits * i.val + j - W.bits * i.val = j by omega]
  · simp [hj, testBit_bv x (show W.bits ≤ j by omega)]

theorem getLane_setLane_of_ne (W : LaneWidth) (l : CacheLine) {i k : Fin W.count} (h : i ≠ k)
    (x : BitVec W.bits) : getLane W (setLane W l i x) k = getLane W l k := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getLane, testBit_getLane, testBit_setLane]
  by_cases hj : j < W.bits
  · have : ¬ (W.bits * i.val ≤ W.bits * k.val + j ∧ W.bits * k.val + j < W.bits * i.val + W.bits) :=
      fun ⟨h1, h2⟩ => h (Fin.ext (lane_unique W.pos hj h1 h2))
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
  · simp [hj]

theorem setLane_getLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) :
    setLane W l i (getLane W l i) = l := by
  apply ext_lane W; intro k
  by_cases h : i = k
  · subst h; rw [getLane_setLane_self]
  · rw [getLane_setLane_of_ne W l h]

theorem setLane_setLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x y : BitVec W.bits) :
    setLane W (setLane W l i x) i y = setLane W l i y := by
  apply ext_lane W; intro k
  by_cases h : i = k
  · subst h; rw [getLane_setLane_self, getLane_setLane_self]
  · rw [getLane_setLane_of_ne W _ h, getLane_setLane_of_ne W _ h, getLane_setLane_of_ne W _ h]

/-! ## `ofLanes` -/

theorem packFields_lt (w : Nat) : ∀ n (f : Nat → Nat), packFields w n f < 2 ^ (w * n)
  | 0, _ => by simp [packFields]
  | n + 1, f => by
    have ih := packFields_lt w n f
    have hf : f n % 2 ^ w + 1 ≤ 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    rw [packFields, Nat.mul_succ, Nat.pow_add]
    calc packFields w n f + 2 ^ (w * n) * (f n % 2 ^ w)
        < 2 ^ (w * n) + 2 ^ (w * n) * (f n % 2 ^ w) := by omega
      _ = 2 ^ (w * n) * (f n % 2 ^ w + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ 2 ^ (w * n) * 2 ^ w := Nat.mul_le_mul_left _ hf

theorem testBit_packFields {w : Nat} (hw : 0 < w) : ∀ n (f : Nat → Nat) (b : Nat),
    (packFields w n f).testBit b = (decide (b < w * n) && (f (b / w)).testBit (b % w))
  | 0, _, b => by simp [packFields]
  | n + 1, f, b => by
    rw [packFields, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (packFields_lt w n f),
      testBit_packFields hw n f b]
    by_cases h1 : b < w * n
    · simp [h1, show b < w * (n + 1) by rw [Nat.mul_succ]; omega]
    · simp only [h1, ite_false, decide_false, Bool.false_and]
      rw [Nat.testBit_mod_two_pow]
      by_cases h2 : b < w * (n + 1)
      · have hd : b / w = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
          (by rw [Nat.mul_comm] at h2; exact h2)
        have hm : b % w = b - w * n := by
          have := Nat.div_add_mod b w; rw [hd] at this; omega
        rw [hd, hm]; simp [h2, show b - w * n < w by rw [Nat.mul_succ] at h2; omega]
      · simp only [h2, decide_false, Bool.false_and]
        rw [Nat.mul_succ] at h2
        simp [show ¬ b - w * n < w by omega]

theorem ofLanes_val (W : LaneWidth) (f : Fin W.count → BitVec W.bits) :
    (ofLanes W f).val = packFields W.bits W.count fun i => if h : i < W.count then (f ⟨i, h⟩).toNat else 0 := by
  show _ % 2 ^ 512 = _
  apply Nat.mod_eq_of_lt
  have := packFields_lt W.bits W.count fun i => if h : i < W.count then (f ⟨i, h⟩).toNat else 0
  rwa [count_mul] at this

theorem getLane_ofLanes (W : LaneWidth) (f : Fin W.count → BitVec W.bits) (i : Fin W.count) :
    getLane W (ofLanes W f) i = f i := by
  have hw := W.pos
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getLane, ofLanes_val, testBit_packFields hw]
  by_cases hj : j < W.bits
  · have he := lane_end W i
    simp only [hj, decide_true, Bool.true_and, div_lane hw hj, mod_lane hj, i.isLt, dite_true,
      show W.bits * i.val + j < W.bits * W.count by rw [count_mul]; omega]
  · simp [hj, testBit_bv (f i) (show W.bits ≤ j by omega)]

theorem ofLanes_getLane (W : LaneWidth) (l : CacheLine) : ofLanes W (getLane W l) = l :=
  ext_lane W fun i => getLane_ofLanes W _ i

theorem getLane_zipLanes (W : LaneWidth) (g : BitVec W.bits → BitVec W.bits → BitVec W.bits)
    (a b : CacheLine) (i : Fin W.count) :
    getLane W (zipLanes W g a b) i = g (getLane W a i) (getLane W b i) :=
  getLane_ofLanes W _ i

theorem getLane_mapLanes (W : LaneWidth) (g : BitVec W.bits → BitVec W.bits) (l : CacheLine)
    (i : Fin W.count) : getLane W (mapLanes W g l) i = g (getLane W l i) :=
  getLane_ofLanes W _ i

/-! ## Whole-value operations against `BitVec 512` -/

theorem toNat_toBitVec (l : CacheLine) : l.toBitVec.toNat = l.val := rfl

theorem toBitVec_and (a b : CacheLine) : (a &&& b).toBitVec = a.toBitVec &&& b.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and]; rfl)

theorem toBitVec_or (a b : CacheLine) : (a ||| b).toBitVec = a.toBitVec ||| b.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_or]; rfl)

theorem toBitVec_xor (a b : CacheLine) : (a ^^^ b).toBitVec = a.toBitVec ^^^ b.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_xor]; rfl)

theorem toBitVec_not (a : CacheLine) : (~~~a).toBitVec = ~~~a.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_not]; rfl)

theorem toBitVec_shiftLeft (a : CacheLine) (n : Nat) : (a <<< n).toBitVec = a.toBitVec <<< n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_shiftLeft]; rfl)

theorem toBitVec_shiftRight (a : CacheLine) (n : Nat) : (a >>> n).toBitVec = a.toBitVec >>> n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight]; rfl)

theorem toBitVec_add (a b : CacheLine) : (a + b).toBitVec = a.toBitVec + b.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add]; rfl)

theorem toBitVec_sub (a b : CacheLine) : (a - b).toBitVec = a.toBitVec - b.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub]; rfl)

theorem toBitVec_mul (a b : CacheLine) : (a * b).toBitVec = a.toBitVec * b.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul]; rfl)

theorem toBitVec_neg (a : CacheLine) : (-a).toBitVec = -a.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_neg]; rfl)

/-! ## Bitwise operations act lane by lane -/

theorem getLane_and (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (a &&& b) i = getLane W a i &&& getLane W b i := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.toNat_and, Nat.testBit_and, testBit_getLane, testBit_getLane, testBit_getLane]
  show (decide _ && (a.val &&& b.val).testBit _) = _
  rw [Nat.testBit_and]; cases decide (j < W.bits) <;> simp

theorem getLane_or (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (a ||| b) i = getLane W a i ||| getLane W b i := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.toNat_or, Nat.testBit_or, testBit_getLane, testBit_getLane, testBit_getLane]
  show (decide _ && (a.val ||| b.val).testBit _) = _
  rw [Nat.testBit_or]; cases decide (j < W.bits) <;> simp

theorem getLane_xor (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (a ^^^ b) i = getLane W a i ^^^ getLane W b i := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.toNat_xor, Nat.testBit_xor, testBit_getLane, testBit_getLane, testBit_getLane]
  show (decide _ && (a.val ^^^ b.val).testBit _) = _
  rw [Nat.testBit_xor]; cases decide (j < W.bits) <;> simp

/-! ## Bytes and halves are lanes -/

theorem halves_eq_lanes (l : CacheLine) :
    l.halves = (getLane LaneWidth.b256 l ⟨0, by decide⟩, getLane LaneWidth.b256 l ⟨1, by decide⟩) := by
  refine Prod.ext ?_ ?_ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [halves, getLane, LaneWidth.b256, Nat.shiftRight_eq_div_pow]

theorem toNat_getByte (l : CacheLine) (i : Fin 64) :
    (getByte l i).toNat = (getLane LaneWidth.b8 l ⟨i.val, by show i.val < 512 / 8; omega⟩).toNat := by
  rw [toNat_getLane]
  show (UInt8.ofNat (l.val / 256 ^ i.val)).toNat = (l.val >>> (8 * i.val)) % 2 ^ 8
  rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_mul]

end Silmaril.Proofs.Prelude.CacheLine

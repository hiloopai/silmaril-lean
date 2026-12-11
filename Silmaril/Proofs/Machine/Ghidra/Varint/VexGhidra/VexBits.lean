module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

/-! # Pure kernel bit-arithmetic lemmas for VEX ↔ Ghidra translation -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

/-! ## Basic bitwise and modular identities -/

private theorem two_pow_eq_two_mul_pred (w : Nat) (hw : 1 ≤ w) :
    2 ^ w = 2 * 2 ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ k => simp [Nat.pow_succ]; omega

theorem testBit_div_pow2 (x k : Nat) : (x / 2 ^ k) % 2 = if x.testBit k then 1 else 0 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ k) % 2 with
  | zero => rfl
  | succ n =>
    have : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : n = 0 := by omega
    subst this; rfl

theorem bit_lt_pow_eq (x w : Nat) (hw : 1 ≤ w) (hx : x < 2 ^ w) :
    x.testBit (w - 1) = decide (2 ^ (w - 1) ≤ x) := by
  have hpow := two_pow_eq_two_mul_pred w hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  by_cases h : 2 ^ (w - 1) ≤ x
  · have hdiv : x / 2 ^ (w - 1) = 1 := by
      have hge : 1 ≤ x / 2 ^ (w - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hlt : x / 2 ^ (w - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    simp [h, hdiv]
  · have hdiv : x / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, hdiv]

private theorem mod2_and (a b : Nat) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h1 : ∀ x, x % 2 = if x.testBit 0 then 1 else 0 := by
    intro x; simpa using testBit_div_pow2 x 0
  rw [h1 (a &&& b), h1 a, h1 b, Nat.testBit_and]
  cases a.testBit 0 <;> cases b.testBit 0 <;> rfl

private theorem mod2_xor (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h1 : ∀ x, x % 2 = if x.testBit 0 then 1 else 0 := by
    intro x; simpa using testBit_div_pow2 x 0
  rw [h1 (a ^^^ b), h1 a, h1 b, Nat.testBit_xor]
  cases a.testBit 0 <;> cases b.testBit 0 <;> rfl

private theorem mod2_or (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have h1 : ∀ x, x % 2 = if x.testBit 0 then 1 else 0 := by
    intro x; simpa using testBit_div_pow2 x 0
  rw [h1 (a ||| b), h1 a, h1 b, Nat.testBit_or]
  cases a.testBit 0 <;> cases b.testBit 0 <;> rfl

private theorem div2_and (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (2 : Nat) = 2 ^ 1 by decide, ← Nat.testBit_add, ← Nat.testBit_add, ← Nat.testBit_add, Nat.testBit_and]

private theorem div2_xor (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, show (2 : Nat) = 2 ^ 1 by decide, ← Nat.testBit_add, ← Nat.testBit_add, ← Nat.testBit_add, Nat.testBit_xor]

private theorem div2_or (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, show (2 : Nat) = 2 ^ 1 by decide, ← Nat.testBit_add, ← Nat.testBit_add, ← Nat.testBit_add, Nat.testBit_or]

theorem and_add_xor (a b : Nat) : (a &&& b) + (a ^^^ b) = a ||| b := by
  suffices h : ∀ n a b, a + b ≤ n → (a &&& b) + (a ^^^ b) = a ||| b from h (a + b) a b (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ n ih =>
    intro a b hab
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; rfl
    · have hih := ih (a / 2) (b / 2) (by omega)
      have hbit : ((a % 2) &&& (b % 2)) + ((a % 2) ^^^ (b % 2)) = (a % 2) ||| (b % 2) := by
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
          rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
          rw [ha, hb] <;> decide
      have h1 := Nat.div_add_mod (a &&& b) 2
      have h2 := Nat.div_add_mod (a ^^^ b) 2
      have h3 := Nat.div_add_mod (a ||| b) 2
      rw [div2_and, mod2_and] at h1
      rw [div2_xor, mod2_xor] at h2
      rw [div2_or, mod2_or] at h3
      omega

theorem add_eq_or_of_and_zero (a b : Nat) (h : a &&& b = 0) : a + b = a ||| b := by
  suffices hs : ∀ n a b, a + b ≤ n → a &&& b = 0 → a + b = a ||| b from
    hs (a + b) a b (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro a b hab _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ n ih =>
    intro a b hab hzero
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; rfl
    · have hdiv0 : (a / 2) &&& (b / 2) = 0 := by
        rw [← div2_and, hzero]
      have hmod0 : (a % 2) &&& (b % 2) = 0 := by
        rw [← mod2_and, hzero]
      have hih := ih (a / 2) (b / 2) (by omega) hdiv0
      have hbit : a % 2 + b % 2 = (a % 2) ||| (b % 2) := by
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
          rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
          rw [ha, hb] at hmod0 ⊢ <;> first | decide | contradiction
      have ha' := Nat.div_add_mod a 2
      have hb' := Nat.div_add_mod b 2
      have hor' := Nat.div_add_mod (a ||| b) 2
      rw [div2_or, mod2_or] at hor'
      omega

theorem xor_eq_or_sub_and (a b : Nat) : (a ||| b) - (a &&& b) = a ^^^ b := by
  have hsum := and_add_xor a b
  omega

theorem xor_eq_or_sub_and_mod (a b w : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    ((a ||| b) + 2 ^ w - (a &&& b)) % 2 ^ w = a ^^^ b := by
  have hsum := and_add_xor a b
  have hxor : a ^^^ b < 2 ^ w := Nat.xor_lt_two_pow ha hb
  have hadd : (a ||| b) + 2 ^ w - (a &&& b) = 2 ^ w + (a ^^^ b) := by omega
  rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hxor]

private theorem mod_sub_of_ge (x m : Nat) (hge : m ≤ x) (hlt : x < 2 * m) :
    x % m = x - m := by
  have heq : x = (x - m) + m := by omega
  have h1 : ((x - m) + m) % m = x - m := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [← heq] at h1
  exact h1

theorem carry_iff (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    ((a + b) % 2 ^ w < a) ↔ 2 ^ w ≤ a + b := by
  by_cases h : 2 ^ w ≤ a + b
  · have hmod := mod_sub_of_ge (a + b) (2 ^ w) h (by omega)
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem ltU_iff_carry (w a b : Nat) (ha : a < 2 ^ w) :
    2 ^ w ≤ b + (2 ^ w - 1 - a) ↔ a < b := by
  omega

theorem sub_max_eq (w a : Nat) (ha : a < 2 ^ w) :
    (2 ^ w - 1 + 2 ^ w - a) % 2 ^ w = 2 ^ w - 1 - a := by
  have heq : 2 ^ w - 1 + 2 ^ w - a = (2 ^ w - 1 - a) + 2 ^ w := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem int_pow_eq (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

theorem scarry_iff (w a b : Nat) (hw : 1 ≤ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    let s := (a + b) % 2 ^ w
    ((((a ^^^ s) &&& (b ^^^ s)) / 2 ^ (w - 1)) % 2 = 1) ↔
      (BitVec.ofNat w a).saddOverflow (BitVec.ofNat w b) = true := by
  intro s
  have hs : s < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hpow := two_pow_eq_two_mul_pred w hw
  rw [testBit_div_pow2, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      bit_lt_pow_eq a w hw ha, bit_lt_pow_eq b w hw hb, bit_lt_pow_eq s w hw hs]
  have h1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := int_pow_eq (w - 1)
  have _h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := int_pow_eq w
  simp only [BitVec.saddOverflow, BitVec.toInt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, ← h1]
  by_cases ha' : 2 ^ (w - 1) ≤ a <;> by_cases hb' : 2 ^ (w - 1) ≤ b
  · have hsval : s = a + b - 2 ^ w := mod_sub_of_ge (a + b) (2 ^ w) (by omega) (by omega)
    by_cases hs' : 2 ^ (w - 1) ≤ s <;>
      simp [ha', hb', hs', show ¬(2 * a < 2 ^ w) by omega, show ¬(2 * b < 2 ^ w) by omega] <;> omega
  · by_cases hge : 2 ^ w ≤ a + b
    · have hsval : s = a + b - 2 ^ w := mod_sub_of_ge (a + b) (2 ^ w) hge (by omega)
      have hs' : ¬ (2 ^ (w - 1) ≤ s) := by omega
      simp [ha', hb', hs', show ¬(2 * a < 2 ^ w) by omega, show 2 * b < 2 ^ w by omega]; omega
    · have hsval : s = a + b := Nat.mod_eq_of_lt (by omega)
      have hs' : 2 ^ (w - 1) ≤ s := by omega
      simp [ha', hb', hs', show ¬(2 * a < 2 ^ w) by omega, show 2 * b < 2 ^ w by omega]; omega
  · by_cases hge : 2 ^ w ≤ a + b
    · have hsval : s = a + b - 2 ^ w := mod_sub_of_ge (a + b) (2 ^ w) hge (by omega)
      have hs' : ¬ (2 ^ (w - 1) ≤ s) := by omega
      simp [ha', hb', hs', show 2 * a < 2 ^ w by omega, show ¬(2 * b < 2 ^ w) by omega]; omega
    · have hsval : s = a + b := Nat.mod_eq_of_lt (by omega)
      have hs' : 2 ^ (w - 1) ≤ s := by omega
      simp [ha', hb', hs', show 2 * a < 2 ^ w by omega, show ¬(2 * b < 2 ^ w) by omega]; omega
  · have hsval : s = a + b := Nat.mod_eq_of_lt (by omega)
    by_cases hs' : 2 ^ (w - 1) ≤ s <;>
      simp [ha', hb', hs', show 2 * a < 2 ^ w by omega, show 2 * b < 2 ^ w by omega] <;> omega

theorem sborrow_iff (w a b : Nat) (hw : 1 ≤ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    let d := (a + 2 ^ w - b) % 2 ^ w
    ((((a ^^^ b) &&& (a ^^^ d)) / 2 ^ (w - 1)) % 2 = 1) ↔
      (BitVec.ofNat w a).ssubOverflow (BitVec.ofNat w b) = true := by
  intro d
  have hd : d < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hpow := two_pow_eq_two_mul_pred w hw
  rw [testBit_div_pow2, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      bit_lt_pow_eq a w hw ha, bit_lt_pow_eq b w hw hb, bit_lt_pow_eq d w hw hd]
  have h1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := int_pow_eq (w - 1)
  have _h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := int_pow_eq w
  simp only [BitVec.ssubOverflow, BitVec.toInt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, ← h1]
  by_cases ha' : 2 ^ (w - 1) ≤ a <;> by_cases hb' : 2 ^ (w - 1) ≤ b
  · by_cases hab : b ≤ a
    · have hdval : d = a - b := by
        show (a + 2 ^ w - b) % 2 ^ w = a - b
        have heq : a + 2 ^ w - b = (a - b) + 2 ^ w := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hd' : ¬ (2 ^ (w - 1) ≤ d) := by omega
      simp [ha', hb', hd', show ¬(2 * a < 2 ^ w) by omega, show ¬(2 * b < 2 ^ w) by omega]; omega
    · have hdval : d = a + 2 ^ w - b := Nat.mod_eq_of_lt (by omega)
      have hd' : 2 ^ (w - 1) ≤ d := by omega
      simp [ha', hb', hd', show ¬(2 * a < 2 ^ w) by omega, show ¬(2 * b < 2 ^ w) by omega]; omega
  · have hdval : d = a - b := by
      show (a + 2 ^ w - b) % 2 ^ w = a - b
      have heq : a + 2 ^ w - b = (a - b) + 2 ^ w := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hd' : 2 ^ (w - 1) ≤ d <;>
      simp [ha', hb', hd', show ¬(2 * a < 2 ^ w) by omega, show 2 * b < 2 ^ w by omega] <;> omega
  · have hdval : d = a + 2 ^ w - b := Nat.mod_eq_of_lt (by omega)
    by_cases hd' : 2 ^ (w - 1) ≤ d <;>
      simp [ha', hb', hd', show 2 * a < 2 ^ w by omega, show ¬(2 * b < 2 ^ w) by omega] <;> omega
  · by_cases hab : b ≤ a
    · have hdval : d = a - b := by
        show (a + 2 ^ w - b) % 2 ^ w = a - b
        have heq : a + 2 ^ w - b = (a - b) + 2 ^ w := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hd' : ¬ (2 ^ (w - 1) ≤ d) := by omega
      simp [ha', hb', hd', show 2 * a < 2 ^ w by omega, show 2 * b < 2 ^ w by omega]; omega
    · have hdval : d = a + 2 ^ w - b := Nat.mod_eq_of_lt (by omega)
      have hd' : 2 ^ (w - 1) ≤ d := by omega
      simp [ha', hb', hd', show 2 * a < 2 ^ w by omega, show 2 * b < 2 ^ w by omega]; omega

theorem shrq_of_iff (res prev : Nat) (hres : res < 2 ^ 64) (hprev : prev < 2 ^ 64) :
    ((((res ^^^ prev) / 2 ^ 63) &&& 1) != 0) =
      (decide ((BitVec.ofNat 64 res).toInt < 0) != decide ((BitVec.ofNat 64 prev).toInt < 0)) := by
  have h1 : ((res ^^^ prev) / 2 ^ 63) &&& 1 = ((res ^^^ prev) / 2 ^ 63) % 2 := Nat.and_one_is_mod _
  rw [h1, testBit_div_pow2, Nat.testBit_xor,
      bit_lt_pow_eq res 64 (by decide) hres, bit_lt_pow_eq prev 64 (by decide) hprev]
  simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hres, Nat.mod_eq_of_lt hprev]
  by_cases hr : 2 ^ 63 ≤ res <;> by_cases hp : 2 ^ 63 ≤ prev <;> simp [hr, hp] <;> omega

theorem replaceLow32_eq (old x : Nat) (hold : old < 2 ^ 64) (hx : x < 2 ^ 32) :
    (old &&& 0xffffffff00000000) ||| x = old / 2 ^ 32 * 2 ^ 32 + x := by
  have hdisj : (old / 2 ^ 32 * 2 ^ 32) &&& x = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 32
    · rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬(32 ≤ j) by omega]
    · have hx0 : x.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hx0]
  rw [add_eq_or_of_and_zero _ _ hdisj]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
  by_cases hi : i < 32
  · have hmask : (0xffffffff00000000 : Nat).testBit i = false := by
      have : ∀ k : Fin 32, (0xffffffff00000000 : Nat).testBit k.val = false := by decide
      exact this ⟨i, hi⟩
    rw [hmask, Bool.and_false, Bool.false_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
    simp [show ¬(32 ≤ i) by omega]
  · have hx0 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hx0, Bool.or_false, Bool.or_false, Nat.mul_comm, Nat.testBit_two_pow_mul]
    simp only [show 32 ≤ i by omega, decide_true, Bool.true_and]
    by_cases hi64 : i < 64
    · have hmask : (0xffffffff00000000 : Nat).testBit i = true := by
        have h32 : ∀ k : Fin 32, (0xffffffff00000000 : Nat).testBit (k.val + 32) = true := by decide
        have heq : (i - 32) + 32 = i := by omega
        rw [← heq]; exact h32 ⟨i - 32, by omega⟩
      rw [hmask, Bool.and_true, ← Nat.testBit_add]
      have : i - 32 + 32 = i := by omega
      rw [this]
    · have hold0 : old.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hold (Nat.pow_le_pow_right (by decide) (by omega)))
      have hold1 : (old / 2 ^ 32).testBit (i - 32) = false := by
        rw [← Nat.testBit_add]
        have : i - 32 + 32 = i := by omega
        rw [this, hold0]
      simp [hold0, hold1]

theorem ite_mask_eq (w c t f : Nat) (hc : c < 2) (ht : t < 2 ^ w) (hf : f < 2 ^ w) :
    let m := (0 + 2 ^ w - c) % 2 ^ w
    let nm := (2 ^ w - 1 + 2 ^ w - m) % 2 ^ w
    (t &&& m) ||| (f &&& nm) = if c = 1 then t else f := by
  intro m nm
  have h1 : ∀ a, a < 2 ^ w → a &&& (2 ^ w - 1) = a := by
    intro a ha
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
  rcases (show c = 0 ∨ c = 1 by omega) with hc0 | hc1
  · subst hc0
    have hm : m = 0 := by show (0 + 2 ^ w - 0) % 2 ^ w = 0; simp
    have hnm : nm = 2 ^ w - 1 := by
      show (2 ^ w - 1 + 2 ^ w - m) % 2 ^ w = 2 ^ w - 1
      rw [hm]
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      have heq : 2 ^ w - 1 + 2 ^ w - 0 = (2 ^ w - 1) + 2 ^ w := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, hnm, Nat.and_zero, Nat.zero_or, h1 f hf]; rfl
  · subst hc1
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hm : m = 2 ^ w - 1 := by
      show (0 + 2 ^ w - 1) % 2 ^ w = 2 ^ w - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hnm : nm = 0 := by
      show (2 ^ w - 1 + 2 ^ w - m) % 2 ^ w = 0
      rw [hm]
      have heq : 2 ^ w - 1 + 2 ^ w - (2 ^ w - 1) = 2 ^ w := by omega
      rw [heq, Nat.mod_self]
    rw [hm, hnm, Nat.and_zero, Nat.or_zero, h1 t ht]; rfl

theorem pack_evalFlags (f : Flags) (d2 : Nat) :
    evalFlags ccOpCopy f.pack d2 = .ok f := by
  cases f with
  | mk cf pf zf sf of_ =>
    cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of_ <;> rfl

theorem pack_lt (f : Flags) : f.pack < bitMod 64 := by
  cases f with
  | mk cf pf zf sf of_ =>
    cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of_ <;> decide

/-! ## Helper for `Fin 256` proofs without deep recursion (16 × 16 grid) -/

private theorem forall_lt_256 (P : Nat → Prop) [DecidablePred P]
    (h : ∀ hi : Fin 16, ∀ lo : Fin 16, P (16 * hi.val + lo.val)) :
    ∀ b, b < 256 → P b := by
  intro b hb
  have heq : 16 * (b / 16) + b % 16 = b := by omega
  rw [← heq]
  exact h ⟨b / 16, by omega⟩ ⟨b % 16, Nat.mod_lt b (by decide)⟩

/-! ## Exact 8-bit extraction via bits 0..7 -/

@[expose] def extractLow8 (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc bit =>
    acc ||| ((if (x &&& 2 ^ bit) = 0 then 0 else 1) * 2 ^ bit % 256)) 0

private theorem extractLow8_mod (x : Nat) : extractLow8 x = extractLow8 (x % 256) := by
  have hbit : ∀ b, b < 8 → ((x &&& 2 ^ b = 0) ↔ ((x % 256) &&& 2 ^ b = 0)) := by
    intro b hb
    have h1 : ∀ n, (n &&& 2 ^ b = 0) ↔ n.testBit b = false := by
      intro n
      constructor
      · intro h
        have := congrArg (fun k => k.testBit b) h
        simp [Nat.testBit_and, Nat.testBit_two_pow_self] at this
        exact this
      · intro h
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : b = i
        · subst hi; simp [h]
        · simp [hi]
    rw [h1 x, h1 (x % 256), show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    simp [hb]
  simp only [extractLow8, List.range, List.range.loop, List.foldl]
  simp only [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
    hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide)]

private theorem extractLow8_lt256 : ∀ b, b < 256 → extractLow8 b = b :=
  forall_lt_256 (fun b => extractLow8 b = b) (by decide)

theorem extractLow8_eq (x : Nat) : extractLow8 x = x % 256 := by
  rw [extractLow8_mod x]
  exact extractLow8_lt256 (x % 256) (Nat.mod_lt x (by decide))

/-! ## SWAR 64-bit popcount equals `BitVec.cpop` -/

@[expose] def swarPopcount64 (x0 : Nat) : Nat :=
  let m1 := (x0 / 2) &&& 0x5555555555555555
  let x1 := (x0 + bitMod 64 - m1) % bitMod 64
  let a2 := x1 &&& 0x3333333333333333
  let b2 := (x1 / 4) &&& 0x3333333333333333
  let x2 := (a2 + b2) % bitMod 64
  let x3 := ((x2 + (x2 / 16)) % bitMod 64) &&& 0x0f0f0f0f0f0f0f0f
  let p4 := (x3 * 0x0101010101010101) % bitMod 64
  (p4 / bitMod 56) % 256

private def swarByte (b : Nat) : Nat :=
  let x1 := b - ((b / 2) &&& 0x55)
  let x2 := (x1 &&& 0x33) + ((x1 / 4) &&& 0x33)
  (x2 + (x2 / 16)) &&& 0x0f

private theorem swarByte_eq : ∀ b, b < 256 → swarByte b = (BitVec.ofNat 8 b).cpop.toNat :=
  forall_lt_256 (fun b => swarByte b = (BitVec.ofNat 8 b).cpop.toNat) (by decide)

private theorem swarByte_le8 : ∀ b, b < 256 → swarByte b ≤ 8 :=
  forall_lt_256 (fun b => swarByte b ≤ 8) (by decide)

private def byteOf (x k : Nat) : Nat := (x / 2 ^ (8 * k)) % 256

private theorem byteOf_lt (x k : Nat) : byteOf x k < 256 := Nat.mod_lt _ (by decide)

private theorem cpopNatRec_add (w n : Nat) (x : BitVec w) (k a : Nat) :
    x.cpopNatRec k (a + n) = x.cpopNatRec k a + n := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [BitVec.cpopNatRec]
    cases x.getLsbD k
    · simp only [Bool.toNat_false, Nat.add_zero]
      exact ih a
    · simp only [Bool.toNat_true]
      have : a + n + 1 = (a + 1) + n := by omega
      rw [this]; exact ih (a + 1)

private theorem cpopNatRec_split (w : Nat) (x : BitVec w) (k m : Nat) :
    x.cpopNatRec (k + m) 0 =
      x.cpopNatRec k 0 + ((x.ushiftRight k).setWidth m).cpopNatRec m 0 := by
  induction m with
  | zero => simp [BitVec.cpopNatRec]
  | succ m ih =>
    have hstep : x.cpopNatRec (k + (m + 1)) 0 =
        x.cpopNatRec (k + m) 0 + (if x.getLsbD (k + m) then 1 else 0) := by
      rw [show k + (m + 1) = (k + m) + 1 by omega, BitVec.cpopNatRec]
      cases x.getLsbD (k + m)
      · simp
      · simp only [Bool.toNat_true, Nat.zero_add, ↓reduceIte]
        simpa using cpopNatRec_add w 1 x (k + m) 0
    have hstep2 : ((x.ushiftRight k).setWidth (m + 1)).cpopNatRec (m + 1) 0 =
        ((x.ushiftRight k).setWidth m).cpopNatRec m 0 +
          (if x.getLsbD (k + m) then 1 else 0) := by
      rw [BitVec.cpopNatRec]
      have hbit : ((x.ushiftRight k).setWidth (m + 1)).getLsbD m = x.getLsbD (k + m) := by
        simp [BitVec.getLsbD_ushiftRight]
      rw [hbit]
      have heq : ∀ j acc, j ≤ m →
          ((x.ushiftRight k).setWidth (m + 1)).cpopNatRec j acc =
            ((x.ushiftRight k).setWidth m).cpopNatRec j acc := by
        intro j
        induction j with
        | zero => intro _ _; rfl
        | succ j ihj =>
          intro acc hj
          simp only [BitVec.cpopNatRec, BitVec.getLsbD_setWidth,
            show j < m + 1 by omega, show j < m by omega, decide_true, Bool.true_and]
          cases (x.ushiftRight k).getLsbD j <;> exact ihj _ (by omega)
      cases x.getLsbD (k + m)
      · simp only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
        exact heq m 0 (Nat.le_refl m)
      · simp only [Bool.toNat_true, Nat.zero_add, ↓reduceIte]
        rw [heq m 1 (Nat.le_refl m)]
        simpa using cpopNatRec_add m 1 ((x.ushiftRight k).setWidth m) m 0
    rw [hstep, hstep2, ih]
    omega

private theorem cpopNatRec_le (w : Nat) (x : BitVec w) (k : Nat) :
    x.cpopNatRec k 0 ≤ k := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec]
    cases x.getLsbD k
    · simp only [Bool.toNat_false, Nat.add_zero]; omega
    · simp only [Bool.toNat_true, Nat.zero_add]
      have := cpopNatRec_add w 1 x k 0
      simp only [Nat.zero_add] at this
      omega

private theorem cpop_ofNat64_bytes (x : Nat) :
    (BitVec.ofNat 64 x).cpop.toNat =
      (BitVec.ofNat 8 (byteOf x 0)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 1)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 2)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 3)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 4)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 5)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 6)).cpop.toNat +
      (BitVec.ofNat 8 (byteOf x 7)).cpop.toNat := by
  have hbyte : ∀ k, k < 8 →
      (((BitVec.ofNat 64 x).ushiftRight (8 * k)).setWidth 8) = BitVec.ofNat 8 (byteOf x k) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, byteOf]
    have hush : ((BitVec.ofNat 64 x).ushiftRight (8 * k)).toNat = (x % 2 ^ 64) / 2 ^ (8 * k) := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hush]
    have hsplit : 2 ^ 64 = 2 ^ (8 * k) * (256 * 2 ^ (8 * (7 - k))) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [hsplit, Nat.mod_mul_right_div_self, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mul_right_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))]
  have htoNat : ∀ w (v : BitVec w), w ≥ 8 → v.cpop.toNat = v.cpopNatRec w 0 := by
    intro w v _
    simp only [BitVec.cpop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cpopNatRec_le w v w) Nat.lt_two_pow_self)
  rw [htoNat 64 _ (by decide)]
  have h64 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 56 8
  have h56 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 48 8
  have h48 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 40 8
  have h40 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 32 8
  have h32 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 24 8
  have h24 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 16 8
  have h16 := cpopNatRec_split 64 (BitVec.ofNat 64 x) 8 8
  have h8 : (BitVec.ofNat 64 x).cpopNatRec 8 0 =
      (((BitVec.ofNat 64 x).ushiftRight 0).setWidth 8).cpopNatRec 8 0 := by
    have := cpopNatRec_split 64 (BitVec.ofNat 64 x) 0 8
    simpa [BitVec.cpopNatRec] using this
  rw [h64, h56, h48, h40, h32, h24, h16, h8]
  rw [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  simp only [htoNat 8 _ (by decide)]

private def packBytes (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + b1 * 2^8 + b2 * 2^16 + b3 * 2^24 + b4 * 2^32 + b5 * 2^40 + b6 * 2^48 + b7 * 2^56

private theorem unpack_bytes64 (x : Nat) (hx : x < bitMod 64) :
    x = packBytes (byteOf x 0) (byteOf x 1) (byteOf x 2) (byteOf x 3)
                  (byteOf x 4) (byteOf x 5) (byteOf x 6) (byteOf x 7) := by
  simp only [packBytes, byteOf, bitMod] at hx ⊢
  omega

private theorem packBytes_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    packBytes b0 b1 b2 b3 b4 b5 b6 b7 < bitMod 64 := by
  simp only [packBytes, bitMod]; omega

private theorem packBytes_testBit (v0 v1 v2 v3 v4 v5 v6 v7 : Nat)
    (hv0 : v0 < 256) (hv1 : v1 < 256) (hv2 : v2 < 256) (hv3 : v3 < 256)
    (hv4 : v4 < 256) (hv5 : v5 < 256) (hv6 : v6 < 256) (hv7 : v7 < 256) (i : Nat) :
    (packBytes v0 v1 v2 v3 v4 v5 v6 v7).testBit i =
      if i < 8 then v0.testBit i
      else if i < 16 then v1.testBit (i - 8)
      else if i < 24 then v2.testBit (i - 16)
      else if i < 32 then v3.testBit (i - 24)
      else if i < 40 then v4.testBit (i - 32)
      else if i < 48 then v5.testBit (i - 40)
      else if i < 56 then v6.testBit (i - 48)
      else if i < 64 then v7.testBit (i - 56)
      else false := by
  have hlow : ∀ n j, j < 8 → n.testBit j = (n % 256).testBit j := by
    intro n j hj
    rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    simp [hj]
  have hshift : ∀ (shift val : Nat),
      packBytes v0 v1 v2 v3 v4 v5 v6 v7 / 2 ^ shift % 256 = val →
      shift ≤ i → i < shift + 8 →
      (packBytes v0 v1 v2 v3 v4 v5 v6 v7).testBit i = val.testBit (i - shift) := by
    intro shift val hval hlo hhi
    have hi : i = (i - shift) + shift := by omega
    rw [← hval, ← hlow _ (i - shift) (by omega), ← Nat.testBit_add, ← hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte]
    have := hshift 0 v0 (by simp only [packBytes]; omega) (by omega) (by omega)
    simpa using this
  · by_cases h1 : i < 16
    · simp only [h0, h1, ↓reduceIte]
      exact hshift 8 v1 (by simp only [packBytes]; omega) (by omega) (by omega)
    · by_cases h2 : i < 24
      · simp only [h0, h1, h2, ↓reduceIte]
        exact hshift 16 v2 (by simp only [packBytes]; omega) (by omega) (by omega)
      · by_cases h3 : i < 32
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          exact hshift 24 v3 (by simp only [packBytes]; omega) (by omega) (by omega)
        · by_cases h4 : i < 40
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            exact hshift 32 v4 (by simp only [packBytes]; omega) (by omega) (by omega)
          · by_cases h5 : i < 48
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
              exact hshift 40 v5 (by simp only [packBytes]; omega) (by omega) (by omega)
            · by_cases h6 : i < 56
              · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                exact hshift 48 v6 (by simp only [packBytes]; omega) (by omega) (by omega)
              · by_cases h7 : i < 64
                · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                  exact hshift 56 v7 (by simp only [packBytes]; omega) (by omega) (by omega)
                · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
                    (packBytes_lt v0 v1 v2 v3 v4 v5 v6 v7 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7)
                    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem and_lt256 (a c : Nat) (hc : c < 256) : a &&& c < 256 :=
  Nat.and_lt_two_pow a (show c < 2 ^ 8 from hc)

private theorem packBytes_and (a0 a1 a2 a3 a4 a5 a6 a7 c : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) (hc : c < 256) :
    packBytes a0 a1 a2 a3 a4 a5 a6 a7 &&& packBytes c c c c c c c c =
      packBytes (a0 &&& c) (a1 &&& c) (a2 &&& c) (a3 &&& c)
                (a4 &&& c) (a5 &&& c) (a6 &&& c) (a7 &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,
      packBytes_testBit a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 i,
      packBytes_testBit c c c c c c c c hc hc hc hc hc hc hc hc i,
      packBytes_testBit (a0 &&& c) (a1 &&& c) (a2 &&& c) (a3 &&& c) (a4 &&& c) (a5 &&& c) (a6 &&& c) (a7 &&& c)
        (and_lt256 a0 c hc) (and_lt256 a1 c hc) (and_lt256 a2 c hc) (and_lt256 a3 c hc)
        (and_lt256 a4 c hc) (and_lt256 a5 c hc) (and_lt256 a6 c hc) (and_lt256 a7 c hc) i]
  by_cases c0 : i < 8
  · simp [c0, Nat.testBit_and]
  · by_cases c1 : i < 16
    · simp [c0, c1, Nat.testBit_and]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, Nat.testBit_and]
      · by_cases c3 : i < 32
        · simp [c0, c1, c2, c3, Nat.testBit_and]
        · by_cases c4 : i < 40
          · simp [c0, c1, c2, c3, c4, Nat.testBit_and]
          · by_cases c5 : i < 48
            · simp [c0, c1, c2, c3, c4, c5, Nat.testBit_and]
            · by_cases c6 : i < 56
              · simp [c0, c1, c2, c3, c4, c5, c6, Nat.testBit_and]
              · by_cases c7 : i < 64
                · simp [c0, c1, c2, c3, c4, c5, c6, c7, Nat.testBit_and]
                · simp [c0, c1, c2, c3, c4, c5, c6, c7]

private theorem packBytes_div_and (a0 a1 a2 a3 a4 a5 a6 a7 k c : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hk : 1 ≤ k ∧ k ≤ 4) (hc : c < 2 ^ (8 - k)) :
    (packBytes a0 a1 a2 a3 a4 a5 a6 a7 / 2 ^ k) &&& packBytes c c c c c c c c =
      packBytes ((a0 / 2 ^ k) &&& c) ((a1 / 2 ^ k) &&& c) ((a2 / 2 ^ k) &&& c) ((a3 / 2 ^ k) &&& c)
                ((a4 / 2 ^ k) &&& c) ((a5 / 2 ^ k) &&& c) ((a6 / 2 ^ k) &&& c) ((a7 / 2 ^ k) &&& c) := by
  have hc256 : c < 256 :=
    Nat.lt_of_lt_of_le hc (show 2 ^ (8 - k) ≤ 2 ^ 8 from Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.testBit_add,
      packBytes_testBit a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 (i + k),
      packBytes_testBit c c c c c c c c hc256 hc256 hc256 hc256 hc256 hc256 hc256 hc256 i,
      packBytes_testBit ((a0 / 2 ^ k) &&& c) ((a1 / 2 ^ k) &&& c) ((a2 / 2 ^ k) &&& c) ((a3 / 2 ^ k) &&& c)
        ((a4 / 2 ^ k) &&& c) ((a5 / 2 ^ k) &&& c) ((a6 / 2 ^ k) &&& c) ((a7 / 2 ^ k) &&& c)
        (and_lt256 _ c hc256) (and_lt256 _ c hc256) (and_lt256 _ c hc256) (and_lt256 _ c hc256)
        (and_lt256 _ c hc256) (and_lt256 _ c hc256) (and_lt256 _ c hc256) (and_lt256 _ c hc256) i]
  have hlane : ∀ (v b : Nat) (alt : Bool), b < 8 →
      ((if b + k < 8 then v.testBit (b + k) else alt) && c.testBit b) =
        ((v / 2 ^ k).testBit b && c.testBit b) := by
    intro v b alt _
    by_cases hbk : b + k < 8
    · simp [hbk, Nat.testBit_add]
    · have hc0 : c.testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hc0]
  by_cases c0 : i < 8
  · simp only [c0, ↓reduceIte, Nat.testBit_and]; exact hlane a0 i _ c0
  · by_cases c1 : i < 16
    · simp only [c0, c1, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega]
      by_cases hbk : i + k < 16
      · have heq2 : i + k - 8 = (i - 8) + k := by omega
        simp [hbk, heq2, Nat.testBit_add]
      · have hc0 : c.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hc0]
    · by_cases c2 : i < 24
      · simp only [c0, c1, c2, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega, show ¬(i + k < 16) by omega]
        by_cases hbk : i + k < 24
        · have heq2 : i + k - 16 = (i - 16) + k := by omega
          simp [hbk, heq2, Nat.testBit_add]
        · have hc0 : c.testBit (i - 16) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hc0]
      · by_cases c3 : i < 32
        · simp only [c0, c1, c2, c3, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega, show ¬(i + k < 16) by omega, show ¬(i + k < 24) by omega]
          by_cases hbk : i + k < 32
          · have heq2 : i + k - 24 = (i - 24) + k := by omega
            simp [hbk, heq2, Nat.testBit_add]
          · have hc0 : c.testBit (i - 24) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hc0]
        · by_cases c4 : i < 40
          · simp only [c0, c1, c2, c3, c4, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega, show ¬(i + k < 16) by omega, show ¬(i + k < 24) by omega, show ¬(i + k < 32) by omega]
            by_cases hbk : i + k < 40
            · have heq2 : i + k - 32 = (i - 32) + k := by omega
              simp [hbk, heq2, Nat.testBit_add]
            · have hc0 : c.testBit (i - 32) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hc0]
          · by_cases c5 : i < 48
            · simp only [c0, c1, c2, c3, c4, c5, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega, show ¬(i + k < 16) by omega, show ¬(i + k < 24) by omega, show ¬(i + k < 32) by omega, show ¬(i + k < 40) by omega]
              by_cases hbk : i + k < 48
              · have heq2 : i + k - 40 = (i - 40) + k := by omega
                simp [hbk, heq2, Nat.testBit_add]
              · have hc0 : c.testBit (i - 40) = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
                simp [hc0]
            · by_cases c6 : i < 56
              · simp only [c0, c1, c2, c3, c4, c5, c6, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega, show ¬(i + k < 16) by omega, show ¬(i + k < 24) by omega, show ¬(i + k < 32) by omega, show ¬(i + k < 40) by omega, show ¬(i + k < 48) by omega]
                by_cases hbk : i + k < 56
                · have heq2 : i + k - 48 = (i - 48) + k := by omega
                  simp [hbk, heq2, Nat.testBit_add]
                · have hc0 : c.testBit (i - 48) = false :=
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
                  simp [hc0]
              · by_cases c7 : i < 64
                · simp only [c0, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte, Nat.testBit_and, show ¬(i + k < 8) by omega, show ¬(i + k < 16) by omega, show ¬(i + k < 24) by omega, show ¬(i + k < 32) by omega, show ¬(i + k < 40) by omega, show ¬(i + k < 48) by omega, show ¬(i + k < 56) by omega]
                  by_cases hbk : i + k < 64
                  · have heq2 : i + k - 56 = (i - 56) + k := by omega
                    simp [hbk, heq2, Nat.testBit_add]
                  · have hc0 : c.testBit (i - 56) = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
                    simp [hc0]
                · simp [c0, c1, c2, c3, c4, c5, c6, c7]

private theorem packBytes_step3 (z0 z1 z2 z3 z4 z5 z6 z7 : Nat)
    (hz0 : z0 ≤ 68 ∧ z0 % 16 ≤ 4) (hz1 : z1 ≤ 68 ∧ z1 % 16 ≤ 4)
    (hz2 : z2 ≤ 68 ∧ z2 % 16 ≤ 4) (hz3 : z3 ≤ 68 ∧ z3 % 16 ≤ 4)
    (hz4 : z4 ≤ 68 ∧ z4 % 16 ≤ 4) (hz5 : z5 ≤ 68 ∧ z5 % 16 ≤ 4)
    (hz6 : z6 ≤ 68 ∧ z6 % 16 ≤ 4) (hz7 : z7 ≤ 68 ∧ z7 % 16 ≤ 4) :
    let w := packBytes z0 z1 z2 z3 z4 z5 z6 z7
    ((w + w / 16) % bitMod 64) &&& 0x0f0f0f0f0f0f0f0f =
      packBytes ((z0 + z0 / 16) &&& 0x0f) ((z1 + z1 / 16) &&& 0x0f)
                ((z2 + z2 / 16) &&& 0x0f) ((z3 + z3 / 16) &&& 0x0f)
                ((z4 + z4 / 16) &&& 0x0f) ((z5 + z5 / 16) &&& 0x0f)
                ((z6 + z6 / 16) &&& 0x0f) ((z7 + z7 / 16) &&& 0x0f) := by
  intro w
  let s0 := z0 + z0 / 16 + (z1 % 16) * 16
  let s1 := z1 + z1 / 16 + (z2 % 16) * 16
  let s2 := z2 + z2 / 16 + (z3 % 16) * 16
  let s3 := z3 + z3 / 16 + (z4 % 16) * 16
  let s4 := z4 + z4 / 16 + (z5 % 16) * 16
  let s5 := z5 + z5 / 16 + (z6 % 16) * 16
  let s6 := z6 + z6 / 16 + (z7 % 16) * 16
  let s7 := z7 + z7 / 16
  have hs0 : s0 < 256 := by omega
  have hs1 : s1 < 256 := by omega
  have hs2 : s2 < 256 := by omega
  have hs3 : s3 < 256 := by omega
  have hs4 : s4 < 256 := by omega
  have hs5 : s5 < 256 := by omega
  have hs6 : s6 < 256 := by omega
  have hs7 : s7 < 256 := by omega
  have hsum : w + w / 16 = packBytes s0 s1 s2 s3 s4 s5 s6 s7 := by
    simp only [w, packBytes, s0, s1, s2, s3, s4, s5, s6, s7]
    omega
  have hlt : packBytes s0 s1 s2 s3 s4 s5 s6 s7 < bitMod 64 :=
    packBytes_lt s0 s1 s2 s3 s4 s5 s6 s7 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
  have hconst0f : (0x0f0f0f0f0f0f0f0f : Nat) = packBytes 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f := by decide
  rw [hsum, Nat.mod_eq_of_lt hlt, hconst0f,
      packBytes_and s0 s1 s2 s3 s4 s5 s6 s7 0x0f hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 (by decide)]
  have hmod16 : ∀ a b, (a + b * 16) &&& 0x0f = a &&& 0x0f := by
    intro a b
    rw [Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 4]
    exact Nat.add_mul_mod_self_right a b 16
  simp only [s0, s1, s2, s3, s4, s5, s6, s7, hmod16]

private theorem packBytes_mul_sum (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (hc0 : c0 ≤ 8) (hc1 : c1 ≤ 8) (hc2 : c2 ≤ 8) (hc3 : c3 ≤ 8)
    (hc4 : c4 ≤ 8) (hc5 : c5 ≤ 8) (hc6 : c6 ≤ 8) (hc7 : c7 ≤ 8) :
    ((packBytes c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101) % bitMod 64) / bitMod 56 % 256 =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  let lo := packBytes c0 (c0 + c1) (c0 + c1 + c2) (c0 + c1 + c2 + c3)
              (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5)
              (c0 + c1 + c2 + c3 + c4 + c5 + c6) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
  let hi := (c1 + c2 + c3 + c4 + c5 + c6 + c7) +
            (c2 + c3 + c4 + c5 + c6 + c7) * 2^8 +
            (c3 + c4 + c5 + c6 + c7) * 2^16 +
            (c4 + c5 + c6 + c7) * 2^24 +
            (c5 + c6 + c7) * 2^32 +
            (c6 + c7) * 2^40 +
            c7 * 2^48
  have hprod : packBytes c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101 = lo + hi * bitMod 64 := by
    simp only [packBytes, lo, hi, bitMod]; omega
  have hlo_lt : lo < bitMod 64 := by
    simp only [packBytes, lo, bitMod]; omega
  rw [hprod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  have h56 : bitMod 56 = 2 ^ 56 := rfl
  rw [h56]
  have hdiv : lo / 2 ^ 56 = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
    simp only [packBytes, lo]; omega
  rw [hdiv, Nat.mod_eq_of_lt (by omega)]

theorem swarPopcount64_eq (x : Nat) (hx : x < bitMod 64) :
    swarPopcount64 x = (BitVec.ofNat 64 x).cpop.toNat := by
  have hx' := unpack_bytes64 x hx
  let b0 := byteOf x 0; let b1 := byteOf x 1; let b2 := byteOf x 2; let b3 := byteOf x 3
  let b4 := byteOf x 4; let b5 := byteOf x 5; let b6 := byteOf x 6; let b7 := byteOf x 7
  have hb0 : b0 < 256 := byteOf_lt x 0; have hb1 : b1 < 256 := byteOf_lt x 1
  have hb2 : b2 < 256 := byteOf_lt x 2; have hb3 : b3 < 256 := byteOf_lt x 3
  have hb4 : b4 < 256 := byteOf_lt x 4; have hb5 : b5 < 256 := byteOf_lt x 5
  have hb6 : b6 < 256 := byteOf_lt x 6; have hb7 : b7 < 256 := byteOf_lt x 7
  have hm1_le : ∀ b, b < 256 → (b / 2) &&& 0x55 ≤ b :=
    forall_lt_256 (fun b => (b / 2) &&& 0x55 ≤ b) (by decide)
  have hx1_lt : ∀ b, b < 256 → b - ((b / 2) &&& 0x55) < 256 :=
    forall_lt_256 (fun b => b - ((b / 2) &&& 0x55) < 256) (by decide)
  have hx2_bnd : ∀ b, b < 256 →
      let x1 := b - ((b / 2) &&& 0x55)
      let x2 := (x1 &&& 0x33) + ((x1 / 4) &&& 0x33)
      x2 ≤ 68 ∧ x2 % 16 ≤ 4 :=
    forall_lt_256 (fun b =>
      let x1 := b - ((b / 2) &&& 0x55)
      let x2 := (x1 &&& 0x33) + ((x1 / 4) &&& 0x33)
      x2 ≤ 68 ∧ x2 % 16 ≤ 4) (by decide)
  have hconst55 : (0x5555555555555555 : Nat) = packBytes 0x55 0x55 0x55 0x55 0x55 0x55 0x55 0x55 := by decide
  have hconst33 : (0x3333333333333333 : Nat) = packBytes 0x33 0x33 0x33 0x33 0x33 0x33 0x33 0x33 := by decide
  have hs1 : (x / 2) &&& 0x5555555555555555 =
      packBytes ((b0 / 2) &&& 0x55) ((b1 / 2) &&& 0x55) ((b2 / 2) &&& 0x55) ((b3 / 2) &&& 0x55)
                ((b4 / 2) &&& 0x55) ((b5 / 2) &&& 0x55) ((b6 / 2) &&& 0x55) ((b7 / 2) &&& 0x55) := by
    rw [hx', hconst55]
    exact packBytes_div_and b0 b1 b2 b3 b4 b5 b6 b7 1 0x55 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 (by decide) (by decide)
  let y0 := b0 - ((b0 / 2) &&& 0x55); let y1 := b1 - ((b1 / 2) &&& 0x55)
  let y2 := b2 - ((b2 / 2) &&& 0x55); let y3 := b3 - ((b3 / 2) &&& 0x55)
  let y4 := b4 - ((b4 / 2) &&& 0x55); let y5 := b5 - ((b5 / 2) &&& 0x55)
  let y6 := b6 - ((b6 / 2) &&& 0x55); let y7 := b7 - ((b7 / 2) &&& 0x55)
  have hy0 : y0 < 256 := hx1_lt b0 hb0; have hy1 : y1 < 256 := hx1_lt b1 hb1
  have hy2 : y2 < 256 := hx1_lt b2 hb2; have hy3 : y3 < 256 := hx1_lt b3 hb3
  have hy4 : y4 < 256 := hx1_lt b4 hb4; have hy5 : y5 < 256 := hx1_lt b5 hb5
  have hy6 : y6 < 256 := hx1_lt b6 hb6; have hy7 : y7 < 256 := hx1_lt b7 hb7
  have hx1 : (x + bitMod 64 - ((x / 2) &&& 0x5555555555555555)) % bitMod 64 =
      packBytes y0 y1 y2 y3 y4 y5 y6 y7 := by
    rw [hs1, hx']
    have hle0 := hm1_le b0 hb0; have hle1 := hm1_le b1 hb1
    have hle2 := hm1_le b2 hb2; have hle3 := hm1_le b3 hb3
    have hle4 := hm1_le b4 hb4; have hle5 := hm1_le b5 hb5
    have hle6 := hm1_le b6 hb6; have hle7 := hm1_le b7 hb7
    have hlt := packBytes_lt y0 y1 y2 y3 y4 y5 y6 y7 hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7
    have heq : packBytes b0 b1 b2 b3 b4 b5 b6 b7 + bitMod 64 -
        packBytes ((b0 / 2) &&& 0x55) ((b1 / 2) &&& 0x55) ((b2 / 2) &&& 0x55) ((b3 / 2) &&& 0x55)
                  ((b4 / 2) &&& 0x55) ((b5 / 2) &&& 0x55) ((b6 / 2) &&& 0x55) ((b7 / 2) &&& 0x55) =
        packBytes y0 y1 y2 y3 y4 y5 y6 y7 + bitMod 64 := by
      simp only [packBytes, y0, y1, y2, y3, y4, y5, y6, y7, bitMod] at hle0 hle1 hle2 hle3 hle4 hle5 hle6 hle7 ⊢
      omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  let z0 := (y0 &&& 0x33) + ((y0 / 4) &&& 0x33); let z1 := (y1 &&& 0x33) + ((y1 / 4) &&& 0x33)
  let z2 := (y2 &&& 0x33) + ((y2 / 4) &&& 0x33); let z3 := (y3 &&& 0x33) + ((y3 / 4) &&& 0x33)
  let z4 := (y4 &&& 0x33) + ((y4 / 4) &&& 0x33); let z5 := (y5 &&& 0x33) + ((y5 / 4) &&& 0x33)
  let z6 := (y6 &&& 0x33) + ((y6 / 4) &&& 0x33); let z7 := (y7 &&& 0x33) + ((y7 / 4) &&& 0x33)
  have hzb0 := hx2_bnd b0 hb0; have hzb1 := hx2_bnd b1 hb1
  have hzb2 := hx2_bnd b2 hb2; have hzb3 := hx2_bnd b3 hb3
  have hzb4 := hx2_bnd b4 hb4; have hzb5 := hx2_bnd b5 hb5
  have hzb6 := hx2_bnd b6 hb6; have hzb7 := hx2_bnd b7 hb7
  have hx2 : ((packBytes y0 y1 y2 y3 y4 y5 y6 y7 &&& 0x3333333333333333) +
      ((packBytes y0 y1 y2 y3 y4 y5 y6 y7 / 4) &&& 0x3333333333333333)) % bitMod 64 =
      packBytes z0 z1 z2 z3 z4 z5 z6 z7 := by
    rw [hconst33,
        packBytes_and y0 y1 y2 y3 y4 y5 y6 y7 0x33 hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7 (by decide),
        packBytes_div_and y0 y1 y2 y3 y4 y5 y6 y7 2 0x33 hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7 (by decide) (by decide)]
    have hlt : packBytes z0 z1 z2 z3 z4 z5 z6 z7 < bitMod 64 :=
      packBytes_lt z0 z1 z2 z3 z4 z5 z6 z7
        (Nat.lt_of_le_of_lt hzb0.1 (by decide)) (Nat.lt_of_le_of_lt hzb1.1 (by decide))
        (Nat.lt_of_le_of_lt hzb2.1 (by decide)) (Nat.lt_of_le_of_lt hzb3.1 (by decide))
        (Nat.lt_of_le_of_lt hzb4.1 (by decide)) (Nat.lt_of_le_of_lt hzb5.1 (by decide))
        (Nat.lt_of_le_of_lt hzb6.1 (by decide)) (Nat.lt_of_le_of_lt hzb7.1 (by decide))
    have heq : packBytes (y0 &&& 0x33) (y1 &&& 0x33) (y2 &&& 0x33) (y3 &&& 0x33)
                         (y4 &&& 0x33) (y5 &&& 0x33) (y6 &&& 0x33) (y7 &&& 0x33) +
               packBytes ((y0 / 4) &&& 0x33) ((y1 / 4) &&& 0x33) ((y2 / 4) &&& 0x33) ((y3 / 4) &&& 0x33)
                         ((y4 / 4) &&& 0x33) ((y5 / 4) &&& 0x33) ((y6 / 4) &&& 0x33) ((y7 / 4) &&& 0x33) =
               packBytes z0 z1 z2 z3 z4 z5 z6 z7 := by
      simp only [packBytes, z0, z1, z2, z3, z4, z5, z6, z7]; omega
    rw [heq, Nat.mod_eq_of_lt hlt]
  have hx3 := packBytes_step3 z0 z1 z2 z3 z4 z5 z6 z7
    hzb0 hzb1 hzb2 hzb3 hzb4 hzb5 hzb6 hzb7
  unfold swarPopcount64
  dsimp only
  rw [hx1, hx2, hx3]
  have hmul := packBytes_mul_sum (swarByte b0) (swarByte b1) (swarByte b2) (swarByte b3)
    (swarByte b4) (swarByte b5) (swarByte b6) (swarByte b7)
    (swarByte_le8 b0 hb0) (swarByte_le8 b1 hb1) (swarByte_le8 b2 hb2) (swarByte_le8 b3 hb3)
    (swarByte_le8 b4 hb4) (swarByte_le8 b5 hb5) (swarByte_le8 b6 hb6) (swarByte_le8 b7 hb7)
  change ((packBytes (swarByte b0) (swarByte b1) (swarByte b2) (swarByte b3)
                     (swarByte b4) (swarByte b5) (swarByte b6) (swarByte b7) *
           0x0101010101010101) % bitMod 64) / bitMod 56 % 256 = _
  rw [hmul, cpop_ofNat64_bytes x]
  rw [swarByte_eq b0 hb0, swarByte_eq b1 hb1, swarByte_eq b2 hb2, swarByte_eq b3 hb3,
      swarByte_eq b4 hb4, swarByte_eq b5 hb5, swarByte_eq b6 hb6, swarByte_eq b7 hb7]

theorem cpop_ofNat_small (w x : Nat) (hw : w ≤ 64) (hx : x < 2 ^ w) :
    (BitVec.ofNat 64 x).cpop.toNat = (BitVec.ofNat w x).cpop.toNat := by
  have hzero : ∀ k, w ≤ k → k ≤ 64 →
      (BitVec.ofNat 64 x).cpopNatRec k 0 = (BitVec.ofNat 64 x).cpopNatRec w 0 := by
    intro k hwk hk64
    induction k with
    | zero =>
      have : w = 0 := by omega
      subst this; rfl
    | succ k ih =>
      by_cases h : w ≤ k
      · rw [BitVec.cpopNatRec]
        have hlsb : (BitVec.ofNat 64 x).getLsbD k = false := by
          simp only [BitVec.getLsbD_ofNat, show k < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))
        rw [hlsb]; simp only [Bool.toNat_false, Nat.add_zero]
        exact ih h (by omega)
      · have : k + 1 = w := by omega
        rw [this]
  have hsame : ∀ k, k ≤ w →
      (BitVec.ofNat 64 x).cpopNatRec k 0 = (BitVec.ofNat w x).cpopNatRec k 0 := by
    intro k hkw
    have hacc : ∀ acc, (BitVec.ofNat 64 x).cpopNatRec k acc = (BitVec.ofNat w x).cpopNatRec k acc := by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro acc
        simp only [BitVec.cpopNatRec, BitVec.getLsbD_ofNat,
          show k < 64 by omega, show k < w by omega, decide_true, Bool.true_and]
        cases x.testBit k <;> exact ih (by omega) _
    exact hacc 0
  have h64 : (BitVec.ofNat 64 x).cpop.toNat = (BitVec.ofNat 64 x).cpopNatRec 64 0 := by
    simp only [BitVec.cpop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cpopNatRec_le 64 _ 64) (by decide))
  have hw' : (BitVec.ofNat w x).cpop.toNat = (BitVec.ofNat w x).cpopNatRec w 0 := by
    simp only [BitVec.cpop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cpopNatRec_le w _ w) Nat.lt_two_pow_self)
  rw [h64, hzero 64 hw (Nat.le_refl 64), hsame w (Nat.le_refl w), hw']

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

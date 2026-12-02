module

public import Silmaril.Crypto.Blake3.Swar.Defs
public import Silmaril.Crypto.Word
import Mathlib.Tactic

/-! # Lane lemmas for the SWAR compression

`rowN a b c d` is the row with lanes `a b c d` (lane `i` at bit `64 i`); `rowU` takes the lanes as
`UInt32`. Every lane operation of `Silmaril.Crypto.Blake3.Swar` maps rows of `UInt32` lanes to the
row of the corresponding `UInt32` operation, so no side conditions appear downstream.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Swar

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar

/-- Four lanes in 64-bit slots. -/
def rowN (a b c d : Nat) : Nat := 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * d + c) + b) + a

/-- Four `UInt32` lanes in 64-bit slots. -/
def rowU (a b c d : UInt32) : Nat := rowN a.toNat b.toNat c.toNat d.toNat

theorem testBit_rowN {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (j : Nat) : (rowN a b c d).testBit j =
      if j < 64 then a.testBit j else if j < 128 then b.testBit (j - 64)
      else if j < 192 then c.testBit (j - 128) else d.testBit (j - 192) := by
  rw [rowN, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hc]
  split_ifs <;> first | omega | simp only [Nat.sub_sub, Nat.reduceAdd]

theorem lt64 (x : UInt32) : x.toNat < 2 ^ 64 :=
  Nat.lt_trans x.toNat_lt (by decide)

theorem testBit_rowU (a b c d : UInt32) (j : Nat) : (rowU a b c d).testBit j =
      if j < 64 then a.toNat.testBit j else if j < 128 then b.toNat.testBit (j - 64)
      else if j < 192 then c.toNat.testBit (j - 128) else d.toNat.testBit (j - 192) :=
  testBit_rowN (lt64 a) (lt64 b) (lt64 c) j

theorem rowN_add (a b c d e f g h : Nat) :
    rowN a b c d + rowN e f g h = rowN (a + e) (b + f) (c + g) (d + h) := by
  simp only [rowN]; ring

theorem laneMask_eq : laneMask = rowN (2 ^ 32 - 1) (2 ^ 32 - 1) (2 ^ 32 - 1) (2 ^ 32 - 1) := by
  decide

theorem land_laneMask {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (_hd : d < 2 ^ 64) :
    Nat.land (rowN a b c d) laneMask = rowN (a % 2 ^ 32) (b % 2 ^ 32) (c % 2 ^ 32) (d % 2 ^ 32) := by
  have m : ∀ x, x % 2 ^ 32 < 2 ^ 64 := fun x => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  apply Nat.eq_of_testBit_eq; intro j
  rw [laneMask_eq]
  show (rowN a b c d &&& _).testBit j = _
  rw [Nat.testBit_and, testBit_rowN ha hb hc, testBit_rowN (by decide) (by decide) (by decide),
    testBit_rowN (m a) (m b) (m c)]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  split_ifs <;> simp [Bool.and_comm]

theorem lt32 (x : UInt32) : x.toNat < 2 ^ 32 := x.toNat_lt

theorem xor_rowU (a b c d e f g h : UInt32) :
    Nat.xor (rowU a b c d) (rowU e f g h) = rowU (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  apply Nat.eq_of_testBit_eq; intro j
  show (rowU a b c d ^^^ rowU e f g h).testBit j = _
  rw [Nat.testBit_xor, testBit_rowU, testBit_rowU, testBit_rowU]
  simp only [UInt32.toNat_xor, Nat.testBit_xor]
  split_ifs <;> rfl

theorem add3_rowU (a b c d e f g h x y z w : UInt32) :
    add3 (rowU a b c d) (rowU e f g h) (rowU x y z w) =
      rowU (a + e + x) (b + f + y) (c + g + z) (d + h + w) := by
  have := lt32 a; have := lt32 b; have := lt32 c; have := lt32 d
  have := lt32 e; have := lt32 f; have := lt32 g; have := lt32 h
  have := lt32 x; have := lt32 y; have := lt32 z; have := lt32 w
  show Nat.land (rowU a b c d + rowU e f g h + rowU x y z w) laneMask = _
  rw [rowU, rowU, rowU, rowN_add, rowN_add, land_laneMask (by omega) (by omega) (by omega) (by omega)]
  simp [rowU, UInt32.toNat_add]

theorem add2_rowU (a b c d e f g h : UInt32) :
    add2 (rowU a b c d) (rowU e f g h) = rowU (a + e) (b + f) (c + g) (d + h) := by
  have := lt32 a; have := lt32 b; have := lt32 c; have := lt32 d
  have := lt32 e; have := lt32 f; have := lt32 g; have := lt32 h
  show Nat.land (rowU a b c d + rowU e f g h) laneMask = _
  rw [rowU, rowU, rowN_add, land_laneMask (by omega) (by omega) (by omega) (by omega)]
  simp [rowU, UInt32.toNat_add]

theorem and_decide_congr {p : Prop} [Decidable p] {x y : Bool} (h : p → x = y) :
    (decide p && x) = (decide p && y) := by
  by_cases hp : p <;> simp [hp, h]

theorem shiftRight_land_laneMask {a b c d n : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : c < 2 ^ 64) (hn : n ≤ 32) :
    Nat.land (Nat.shiftRight (rowN a b c d) n) laneMask =
      rowN (a >>> n % 2 ^ 32) (b >>> n % 2 ^ 32) (c >>> n % 2 ^ 32) (d >>> n % 2 ^ 32) := by
  have m : ∀ x, x >>> n % 2 ^ 32 < 2 ^ 64 :=
    fun x => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  apply Nat.eq_of_testBit_eq; intro j
  rw [laneMask_eq]
  show (rowN a b c d >>> n &&& _).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_rowN ha hb hc,
    testBit_rowN (by decide) (by decide) (by decide), testBit_rowN (m a) (m b) (m c)]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  split_ifs <;> rw [Bool.and_comm] <;> apply and_decide_congr <;> intro _ <;>
    first | omega | exact congrArg (Nat.testBit _) (by omega)

theorem rotr_lane (x : UInt32) {n : Nat} (hn : n < 32) :
    (x.toNat + x.toNat <<< 32) >>> n % 2 ^ 32 = (Word.rotateRight x ⟨n, hn⟩).toNat := by
  have hx := lt32 x
  simp only [Word.rotateRight, rotr32, BitVec.toNat_rotateRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hn, UInt32.toNat_ofNat']
  have e : x.toNat + x.toNat <<< 32 = 2 ^ 32 * x.toNat ||| x.toNat := by
    rw [← Nat.two_pow_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; ring
  rw [e]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_two_pow_mul,
    Nat.testBit_shiftLeft]
  by_cases hj : j < 32 <;> simp only [hj, decide_true, decide_false, Bool.true_and, Bool.false_and]
  by_cases h2 : 32 ≤ n + j
  · have : x.toNat.testBit (n + j) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h2))
    simp [this, h2, show 32 - n ≤ j by omega, show n + j - 32 = j - (32 - n) by omega]
  · simp [h2, show ¬ 32 - n ≤ j by omega]

theorem rotr_rowU (a b c d : UInt32) {n : Nat} (hn : n < 32) :
    rotr (rowU a b c d) n = rowU (Word.rotateRight a ⟨n, hn⟩) (Word.rotateRight b ⟨n, hn⟩)
      (Word.rotateRight c ⟨n, hn⟩) (Word.rotateRight d ⟨n, hn⟩) := by
  have := lt32 a; have := lt32 b; have := lt32 c; have := lt32 d
  have e : Nat.add (rowU a b c d) (Nat.shiftLeft (rowU a b c d) 32) =
      rowN (a.toNat + a.toNat <<< 32) (b.toNat + b.toNat <<< 32) (c.toNat + c.toNat <<< 32)
        (d.toNat + d.toNat <<< 32) := by
    show rowU a b c d + rowU a b c d <<< 32 = _
    simp only [rowU, rowN, Nat.shiftLeft_eq]; ring
  rw [rotr, e, shiftRight_land_laneMask (by rw [Nat.shiftLeft_eq]; omega)
    (by rw [Nat.shiftLeft_eq]; omega) (by rw [Nat.shiftLeft_eq]; omega) (by omega)]
  simp only [rowU, rotr_lane _ hn]

theorem rowMask_eq : rowMask = 2 ^ 256 - 1 := by decide

theorem rowN_lt {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hd : d < 2 ^ 64) : rowN a b c d < 2 ^ 256 := by
  unfold rowN; omega

private theorem rot_div_mod {lo X Y k : Nat} (hlo : lo < 2 ^ k) (hX : X < 2 ^ 256) :
    (lo + 2 ^ k * (X + 2 ^ 256 * Y)) / 2 ^ k % 2 ^ 256 = X := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX]

theorem laneRot_rowU (a b c d : UInt32) :
    laneRot (rowU a b c d) 1 = rowU b c d a ∧ laneRot (rowU a b c d) 2 = rowU c d a b ∧
      laneRot (rowU a b c d) 3 = rowU d a b c := by
  have := lt64 a; have := lt64 b; have := lt64 c; have := lt64 d
  unfold laneRot
  simp only [rowMask_eq, Nat.add_eq, Nat.land_eq, Nat.shiftLeft_eq', Nat.shiftRight_eq',
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.shiftLeft_eq]
  unfold rowU
  refine ⟨?_, ?_, ?_⟩
  · rw [show rowN a.toNat b.toNat c.toNat d.toNat + rowN a.toNat b.toNat c.toNat d.toNat * 2 ^ 256 =
        a.toNat + 2 ^ (64 * 1) * (rowN b.toNat c.toNat d.toNat a.toNat +
          2 ^ 256 * rowN b.toNat c.toNat d.toNat 0) by unfold rowN; ring]
    exact rot_div_mod (by omega) (rowN_lt (by omega) (by omega) (by omega) (by omega))
  · rw [show rowN a.toNat b.toNat c.toNat d.toNat + rowN a.toNat b.toNat c.toNat d.toNat * 2 ^ 256 =
        (a.toNat + 2 ^ 64 * b.toNat) + 2 ^ (64 * 2) * (rowN c.toNat d.toNat a.toNat b.toNat +
          2 ^ 256 * rowN c.toNat d.toNat 0 0) by unfold rowN; ring]
    exact rot_div_mod (by omega) (rowN_lt (by omega) (by omega) (by omega) (by omega))
  · rw [show rowN a.toNat b.toNat c.toNat d.toNat + rowN a.toNat b.toNat c.toNat d.toNat * 2 ^ 256 =
        (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat) + 2 ^ (64 * 3) *
          (rowN d.toNat a.toNat b.toNat c.toNat + 2 ^ 256 * rowN d.toNat 0 0 0) by unfold rowN; ring]
    exact rot_div_mod (by omega) (rowN_lt (by omega) (by omega) (by omega) (by omega))

theorem gather_toNat (a b c d : UInt32) : gather a.toNat b.toNat c.toNat d.toNat = rowU a b c d := by
  unfold gather
  simp only [Nat.add_eq, Nat.shiftLeft_eq']
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  unfold rowU rowN
  ring

end Silmaril.Proofs.Crypto.Blake3.Swar

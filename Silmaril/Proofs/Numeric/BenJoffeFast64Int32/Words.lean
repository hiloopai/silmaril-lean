module

public import Silmaril.Numeric.BenJoffeFast64Int32.Defs

public section

namespace Silmaril.Proofs.Numeric.BenJoffeFast64Int32

theorem ofInt_sub (w : Nat) (x y : Int) :
    BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem toNat_ofInt_eq {w : Nat} {x : Int} (lo : 0 ≤ x) (hi : x < 2 ^ w) :
    (BitVec.ofInt w x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]
  change (x % (2 : Int) ^ w).toNat = x.toNat
  exact congrArg Int.toNat (Int.emod_eq_of_lt lo hi)

private theorem narrow_signed {v w : Nat} (h : v ≤ w) (x : BitVec w) :
    x.setWidth v = BitVec.ofInt v x.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, BitVec.toInt_ofInt, BitVec.toInt_eq_toNat_bmod x,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow _ h)]

theorem narrow_ofInt {v w : Nat} (h : v ≤ w) (x : Int) :
    (BitVec.ofInt w x).setWidth v = BitVec.ofInt v x := by
  rw [narrow_signed h]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow _ h)]

theorem narrow_sub {v w : Nat} (h : v ≤ w) (x y : BitVec w) :
    (x - y).setWidth v = x.setWidth v - y.setWidth v := by
  calc
    _ = (BitVec.ofInt w (x.toInt - y.toInt)).setWidth v := by
      rw [ofInt_sub, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    _ = _ := by rw [narrow_ofInt h, ofInt_sub, ← narrow_signed h, ← narrow_signed h]

theorem narrow_add_offset (x bump : BitVec 64) (k : Int) :
    x.setWidth 32 + BitVec.ofInt 32 k + bump.setWidth 32 =
      BitVec.ofInt 32 ((x + bump).toInt + k) := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofInt 32 k), ← BitVec.add_assoc,
    ← BitVec.setWidth_add _ _ (by decide), narrow_signed (by decide),
    ← BitVec.ofInt_add]

end Silmaril.Proofs.Numeric.BenJoffeFast64Int32

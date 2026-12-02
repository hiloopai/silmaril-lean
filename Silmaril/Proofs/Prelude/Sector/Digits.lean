module

public import Silmaril.Prelude.Sector.Digits.Defs
public import Silmaril.Prelude.Bytes.Digits.Thms
import Silmaril.Proofs.Prelude.Sector.Basic
import Silmaril.Proofs.Prelude.Sector.Page
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Sector.Digits.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Sector.Digits

open Silmaril Silmaril.KBytes Silmaril.Base256
open Silmaril.Proofs.Prelude.Sector (pow256_pos pow256_sub_succ div_hi digit_lo digit_mod
  uint8_ofNat_toNat_add)

theorem setDigit_lt {v k i : Nat} (hv : v < 256 ^ k) (hi : i < k) (b : UInt8) :
    setDigit v i b < 256 ^ k := by
  have hb := b.toNat_lt
  have hlo := Nat.mod_lt v (pow256_pos i)
  have hhi : v / 256 ^ (i + 1) < 256 ^ (k - 1 - i) := by
    rw [Nat.div_lt_iff_lt_mul (pow256_pos _), ← Nat.pow_add]
    rwa [show k - 1 - i + (i + 1) = k by omega]
  have hmid : b.toNat + 256 * (v / 256 ^ (i + 1)) + 1 ≤ 256 ^ (k - i) := by
    rw [show k - i = (k - 1 - i) + 1 by omega, Nat.pow_succ (n := 256) (m := k - 1 - i)]
    have h1 : 256 * (v / 256 ^ (i + 1) + 1) ≤ 256 * 256 ^ (k - 1 - i) :=
      Nat.mul_le_mul_left _ hhi
    rw [Nat.mul_comm (256 ^ (k - 1 - i))]
    omega
  have h2 : 256 ^ i * (b.toNat + 256 * (v / 256 ^ (i + 1)) + 1) ≤ 256 ^ i * 256 ^ (k - i) :=
    Nat.mul_le_mul_left _ hmid
  rw [← Nat.pow_add, show i + (k - i) = k by omega, Nat.mul_add, Nat.mul_one] at h2
  unfold setDigit
  omega

theorem digit_setDigit_self (v i : Nat) (b : UInt8) : digit (setDigit v i b) i = b := by
  rw [digit, setDigit, div_hi (Nat.mod_lt _ (pow256_pos _)) (Nat.le_refl _), Nat.sub_self,
    Nat.pow_zero, Nat.div_one, uint8_ofNat_toNat_add]

theorem digit_setDigit_of_ne (v : Nat) {i j : Nat} (h : i ≠ j) (b : UInt8) :
    digit (setDigit v i b) j = digit v j := by
  rw [digit, digit, setDigit]
  rcases Nat.lt_or_gt_of_ne h with hij | hij
  · rw [div_hi (Nat.mod_lt _ (pow256_pos _)) (Nat.le_of_lt hij)]
    have e : (b.toNat + 256 * (v / 256 ^ (i + 1))) / 256 = v / 256 ^ (i + 1) := by
      have := b.toNat_lt; omega
    rw [pow256_sub_succ hij, ← Nat.div_div_eq_div_mul, e, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show i + 1 + (j - i - 1) = j by omega]
  · rw [digit_lo hij, digit_mod hij]

theorem getElem_unpack (k v j : Nat) (h : j < (unpack k v).length) :
    (unpack k v)[j] = digit v j :=
  Proofs.Prelude.Sector.getElem_unpack k v j h

theorem getElem?_unpack (k v j : Nat) (h : j < k) : (unpack k v)[j]? = some (digit v j) := by
  rw [List.getElem?_eq_getElem (by rw [length_unpack]; exact h), getElem_unpack]

theorem unpack_setDigit (k v i : Nat) (b : UInt8) :
    unpack k (setDigit v i b) = (unpack k v).set i b := by
  apply List.ext_getElem (by simp [length_unpack])
  intro j h1 h2
  rw [getElem_unpack, List.getElem_set]
  split
  · rename_i e; subst e; exact digit_setDigit_self v i b
  · rename_i e; rw [digit_setDigit_of_ne v e, getElem_unpack]

theorem leVal_lt (bs : List UInt8) : leVal bs < 256 ^ bs.length :=
  Proofs.Prelude.Sector.leVal_lt bs

theorem unpack_mod_pow (k v : Nat) : unpack k (v % 256 ^ k) = unpack k v :=
  Proofs.Prelude.Sector.Page.unpack_mod_pow k v

theorem unpack_add (a b v : Nat) : unpack (a + b) v = unpack a v ++ unpack b (v / 256 ^ a) :=
  Proofs.Prelude.Sector.Page.unpack_add a b v

end Silmaril.Proofs.Prelude.Sector.Digits

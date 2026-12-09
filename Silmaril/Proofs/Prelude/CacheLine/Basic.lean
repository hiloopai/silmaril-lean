module

public import Silmaril.Prelude.CacheLine.Defs
public import Silmaril.Prelude.Sector.Digits.Thms

/-! # Cache lines: longer proofs -/

set_option exponentiation.threshold 512

@[expose] public section

namespace Silmaril.Proofs.Prelude.CacheLine

open Silmaril Silmaril.CacheLine Silmaril.KBytes

theorem ext_val {s t : CacheLine} (h : s.val = t.val) : s = t := by
  cases s; cases t; cases h; rfl

theorem ofNat?_eq_some_iff (n : Nat) (l : CacheLine) : ofNat? n = some l ↔ l.val = n := by
  unfold ofNat?
  split
  · rename_i hn
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← Option.some.inj e]
    · subst e; rfl
  · rename_i hn
    refine ⟨fun e => (by cases e), fun e => ?_⟩
    subst e; exact absurd l.isLt hn

theorem two_pow_512 : (2 : Nat) ^ 512 = 256 ^ 64 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

theorem toList_toBytesLE (l : CacheLine) : (toBytesLE l).toList = toListLE l := by
  simp [toBytesLE]

theorem toBytesLE_ofBytesLE (v : Vector UInt8 64) : toBytesLE (ofBytesLE v) = v := by
  have hlt : leVal v.toList < 2 ^ 512 := two_pow_512 ▸ (by simpa using Base256.leVal_lt v.toList)
  have hv : (ofBytesLE v).val = leVal v.toList := Nat.mod_eq_of_lt hlt
  apply Vector.toList_inj.mp
  rw [toList_toBytesLE, toListLE, hv]
  have hl : v.toList.length = 64 := by simp
  have := unpack_leVal v.toList
  rw [hl] at this
  exact this

theorem ofListLE?_eq_some_iff (bs : List UInt8) (l : CacheLine) :
    ofListLE? bs = some l ↔ toListLE l = bs := by
  unfold ofListLE?
  split
  · rename_i h
    constructor
    · intro e
      have e' := Option.some.inj e
      subst e'
      rw [← toList_toBytesLE, toBytesLE_ofBytesLE]
      rfl
    · intro e
      subst e
      apply congrArg some
      apply ext_val
      have hlt : leVal (toListLE l) < 2 ^ 512 := two_pow_512 ▸ (by
        simpa [toListLE, length_unpack] using Base256.leVal_lt (toListLE l))
      show leVal (toListLE l) % 2 ^ 512 = l.val
      rw [Nat.mod_eq_of_lt hlt, toListLE, leVal_unpack, ← two_pow_512, Nat.mod_eq_of_lt l.isLt]
  · rename_i h
    constructor
    · intro e; cases e
    · intro e; subst e; exact absurd (length_unpack _ _) h

theorem halves_ofHalves (lo hi : BitVec 256) : (ofHalves lo hi).halves = (lo, hi) := by
  have h1 := lo.isLt
  simp only [halves, ofHalves]
  congr 1
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h1,
      Nat.zero_add, Nat.mod_eq_of_lt hi.isLt]

theorem ofHalves_halves (l : CacheLine) : ofHalves l.halves.1 l.halves.2 = l := by
  apply ext_val
  have hq : l.val / 2 ^ 256 < 2 ^ 256 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact l.isLt
  simp only [halves, ofHalves, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  exact Nat.mod_add_div _ _

theorem toListLE_ofHalves (lo hi : BitVec 256) :
    toListLE (ofHalves lo hi) = unpack 32 lo.toNat ++ unpack 32 hi.toNat := by
  have h256 : (2 : Nat) ^ 256 = 256 ^ 32 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  simp only [toListLE, ofHalves]
  rw [show (64 : Nat) = 32 + 32 from rfl, Base256.unpack_add, ← Base256.unpack_mod_pow 32 (lo.toNat + _),
    ← h256, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

end Silmaril.Proofs.Prelude.CacheLine

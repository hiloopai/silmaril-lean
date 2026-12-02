module

public import Silmaril.Prelude.PackedNat.Bytes.Defs
public import Silmaril.Prelude.PackedNat.Thms
public import Silmaril.Prelude.Bytes.Digits.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PackedNat.Bytes.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.PackedNat.Bytes

open Silmaril Silmaril.PackedNat Silmaril.KBytes

variable {bits : Nat}

theorem leVal_replicate_zero (n : Nat) : leVal (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, leVal, ih]; rfl

theorem getElem?_toListLE (x : PackedNat bits) {i : Nat} (h : i < bits / 8) :
    x.toListLE[i]? = some (x.getByte i) := by
  rw [toListLE, Base256.getElem?_unpack _ _ _ h, getByte_eq]

theorem ofListLE?_eq_some_iff (bs : List UInt8) (x : PackedNat bits) :
    ofListLE? bs = some x ↔ bs.length ≤ bits / 8 ∧ x.val = leVal bs := by
  unfold ofListLE?
  split
  · rename_i h
    exact ⟨fun e => by cases e; exact ⟨h, rfl⟩, fun ⟨_, e⟩ => by
      rw [Option.some.injEq]; exact PackedNat.ext e.symm⟩
  · rename_i h
    exact ⟨nofun, fun ⟨h', _⟩ => absurd h' h⟩

theorem toListLE_of_ofListLE? {bs : List UInt8} {x : PackedNat bits} (h : ofListLE? bs = some x) :
    x.toListLE = bs ++ List.replicate (bits / 8 - bs.length) 0 := by
  obtain ⟨hl, hv⟩ := (ofListLE?_eq_some_iff bs x).1 h
  have e : leVal (bs ++ List.replicate (bits / 8 - bs.length) 0) = leVal bs := by
    rw [leVal_append, leVal_replicate_zero, Nat.mul_zero, Nat.add_zero]
  have hlen : (bs ++ List.replicate (bits / 8 - bs.length) 0).length = bits / 8 := by
    simp only [List.length_append, List.length_replicate]; omega
  have := unpack_leVal (bs ++ List.replicate (bits / 8 - bs.length) 0)
  rw [hlen, e] at this
  rw [toListLE, hv, this]

theorem getByte_of_ofListLE? {bs : List UInt8} {x : PackedNat bits} (h : ofListLE? bs = some x)
    (i : Nat) : x.getByte i = bs[i]?.getD 0 := by
  obtain ⟨hl, hv⟩ := (ofListLE?_eq_some_iff bs x).1 h
  by_cases hi : i < bs.length
  · have e := getElem?_toListLE x (i := i) (by omega)
    rw [toListLE_of_ofListLE? h, List.getElem?_append_left hi] at e
    rw [List.getElem?_eq_getElem hi] at e ⊢
    exact (Option.some.inj e).symm
  · rw [List.getElem?_eq_none (by omega), Option.getD_none, ← UInt8.toNat_inj, toNat_getByte, hv]
    have hlt : leVal bs < 256 ^ i :=
      Nat.lt_of_lt_of_le (Base256.leVal_lt bs) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt]; rfl

theorem ofListLE?_toListLE (h8 : bits % 8 = 0) (x : PackedNat bits) :
    ofListLE? x.toListLE = some x := by
  rw [ofListLE?_eq_some_iff, toListLE, length_unpack, leVal_unpack]
  refine ⟨Nat.le_refl _, ?_⟩
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, show 8 * (bits / 8) = bits by omega,
    Nat.mod_eq_of_lt x.isLt]

theorem ofListLE?_eq_none_iff (bs : List UInt8) :
    (ofListLE? bs : Option (PackedNat bits)) = none ↔ bits / 8 < bs.length := by
  unfold ofListLE?
  split
  · rename_i h; exact ⟨nofun, fun h' => absurd h (by omega)⟩
  · rename_i h; exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem getElem_toListLE (x : PackedNat bits) {i : Nat} (h : i < x.toListLE.length) :
    x.toListLE[i] = x.getByte i :=
  (Base256.getElem_unpack _ _ _ h).trans (getByte_eq x i).symm

theorem two_pow_eq_pow256 {n : Nat} (h8 : n % 8 = 0) : 2 ^ n = 256 ^ (n / 8) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, show 8 * (n / 8) = n by omega]

theorem toListLE_join {lo hi : Nat} (a : PackedNat lo) (b : PackedNat hi) (hlo : lo % 8 = 0)
    (hhi : hi % 8 = 0) : (PackedNat.join a b).toListLE = a.toListLE ++ b.toListLE := by
  have hv := PackedNat.val_join a b
  have hpos : 0 < 2 ^ lo := Nat.two_pow_pos lo
  rw [toListLE, toListLE, toListLE, show (lo + hi) / 8 = lo / 8 + hi / 8 by omega,
    Base256.unpack_add, ← two_pow_eq_pow256 hlo, ← Base256.unpack_mod_pow, ← two_pow_eq_pow256 hlo,
    hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt, Nat.add_mul_div_left _ _ hpos,
    Nat.div_eq_of_lt a.isLt, Nat.zero_add]

theorem toListLE_xor (x y : PackedNat bits) :
    (x ^^^ y).toListLE = List.zipWith (· ^^^ ·) x.toListLE y.toListLE := by
  apply List.ext_getElem
  · simp only [List.length_zipWith, toListLE, length_unpack, Nat.min_self]
  · intro i h1 h2
    rw [List.getElem_zipWith, getElem_toListLE, getElem_toListLE, getElem_toListLE,
      PackedNat.getByte_xor]

end Silmaril.Proofs.Prelude.PackedNat.Bytes

module

public import Silmaril.Machine.PageStorage.Lanes.Defs
public import Silmaril.Prelude.Sector.Digits.Thms
public import Silmaril.Prelude.Sector.Chunk.Thms
import Silmaril.Proofs.Machine.PageStorage.Slices
import Init.Omega

/-! Proofs for `Silmaril.Machine.PageStorage.Lanes.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Machine.PageStorage.Lanes

open Silmaril Silmaril.KBytes Silmaril.Base256 Silmaril.Crypto.Blake3
open Silmaril.Machine.PageStorage Silmaril.Machine.PageStorage.LaneTree

theorem pow256_eq (m : Nat) : (256 : Nat) ^ (32 * m) = 2 ^ (256 * m) := by
  rw [show (256 : Nat) ^ (32 * m) = (2 ^ 8) ^ (32 * m) from rfl, ← Nat.pow_mul]
  congr 1; omega

theorem two_pow_256 : (2 : Nat) ^ 256 = 256 ^ 32 := (pow256_eq 1).symm

theorem lane_lt (w : O256) : w.toNat < 256 ^ 32 := two_pow_256 ▸ w.isLt

theorem length_toListLE : ∀ {h : Nat} (t : LaneTree h), t.toListLE.length = 32 * 2 ^ h
  | _, .leaf w => by simp [toListLE, length_unpack]
  | _, .node l r => by
    rw [toListLE, List.length_append, length_toListLE l, length_toListLE r, Nat.pow_succ]
    omega

theorem getElem?_toListLE : ∀ {h : Nat} (t : LaneTree h) (i : Nat), i < 32 * 2 ^ h →
    t.toListLE[i]? = some (t.get i)
  | _, .leaf w, i, hi => getElem?_unpack 32 w.toNat i (by simpa using hi)
  | h + 1, .node l r, i, hi => by
    rw [toListLE, List.getElem?_append, length_toListLE, LaneTree.get]
    have hb : 32 * 2 ^ (h + 1) = 32 * 2 ^ h + 32 * 2 ^ h := by rw [Nat.pow_succ]; omega
    split
    · rename_i hl; exact getElem?_toListLE l i hl
    · rename_i hl; exact getElem?_toListLE r (i - 32 * 2 ^ h) (by omega)

theorem toNat_setDigit (w : O256) {i : Nat} (hi : i < 32) (b : UInt8) :
    (BitVec.ofNat 256 (setDigit w.toNat i b)).toNat = setDigit w.toNat i b := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (two_pow_256 ▸ setDigit_lt (lane_lt w) hi b)]

theorem get_set_self : ∀ {h : Nat} (t : LaneTree h) (i : Nat), i < 32 * 2 ^ h → ∀ b : UInt8,
    (t.set i b).get i = b
  | _, .leaf w, i, hi, b => by
    have hi : i < 32 := by simpa using hi
    simp only [LaneTree.set, hi, ↓reduceIte, LaneTree.get, toNat_setDigit w hi,
      digit_setDigit_self]
  | h + 1, .node l r, i, hi, b => by
    have hb : 32 * 2 ^ (h + 1) = 32 * 2 ^ h + 32 * 2 ^ h := by rw [Nat.pow_succ]; omega
    unfold LaneTree.set LaneTree.get
    by_cases hl : i < 32 * 2 ^ h
    · simp only [hl, ↓reduceIte]; exact get_set_self l i hl b
    · simp only [hl, ↓reduceIte]; exact get_set_self r _ (by omega) b

theorem get_set_of_ne : ∀ {h : Nat} (t : LaneTree h) (i j : Nat), i < 32 * 2 ^ h →
    j < 32 * 2 ^ h → i ≠ j → ∀ b : UInt8, (t.set i b).get j = t.get j
  | _, .leaf w, i, j, hi, _, hij, b => by
    have hi : i < 32 := by simpa using hi
    simp only [LaneTree.set, hi, ↓reduceIte, LaneTree.get, toNat_setDigit w hi,
      digit_setDigit_of_ne _ hij]
  | h + 1, .node l r, i, j, hi, hj, hij, b => by
    have hb : 32 * 2 ^ (h + 1) = 32 * 2 ^ h + 32 * 2 ^ h := by rw [Nat.pow_succ]; omega
    unfold LaneTree.set LaneTree.get
    by_cases hl : i < 32 * 2 ^ h <;> by_cases hr : j < 32 * 2 ^ h <;>
      simp only [hl, hr, ↓reduceIte]
    · exact get_set_of_ne l i j hl hr hij b
    · exact get_set_of_ne r _ _ (by omega) (by omega) (by omega) b

theorem unpack_zero : ∀ k, unpack k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by rw [unpack, Nat.zero_div, unpack_zero k]; rfl

theorem toListLE_replicate_zero : ∀ h : Nat,
    (replicate h 0).toListLE = List.replicate (32 * 2 ^ h) 0
  | 0 => by simp [replicate, toListLE, unpack_zero]
  | h + 1 => by
    rw [replicate, toListLE, toListLE_replicate_zero h, List.replicate_append_replicate,
      Nat.pow_succ]
    congr 1; omega

theorem toListLE_ofListLE : ∀ (h : Nat) (bs : List UInt8), bs.length = 32 * 2 ^ h →
    (ofListLE h bs).toListLE = bs
  | 0, bs, hl => by
    have hl : bs.length = 32 := by simpa using hl
    rw [ofListLE, toListLE, BitVec.toNat_ofNat, two_pow_256, unpack_mod_pow, ← hl, unpack_leVal]
  | h + 1, bs, hl => by
    have hb : 32 * 2 ^ (h + 1) = 32 * 2 ^ h + 32 * 2 ^ h := by rw [Nat.pow_succ]; omega
    rw [ofListLE, toListLE, toListLE_ofListLE h _ (by rw [List.length_take]; omega),
      toListLE_ofListLE h _ (by rw [List.length_drop]; omega), List.take_append_drop]

theorem leVal_toListLE : ∀ {h : Nat} (t : LaneTree h), leVal t.toListLE = t.toNat
  | _, .leaf w => by rw [toListLE, leVal_unpack, Nat.mod_eq_of_lt (lane_lt w)]; rfl
  | h + 1, .node l r => by
    rw [toListLE, leVal_append, leVal_toListLE l, leVal_toListLE r, length_toListLE, toNat,
      pow256_eq]

theorem toListLE_left {h : Nat} (t : LaneTree (h + 1)) :
    t.left.toListLE = t.toListLE.take (32 * 2 ^ h) := by
  match t with
  | .node l r => rw [left, toListLE, List.take_left' (length_toListLE l)]

theorem toListLE_right {h : Nat} (t : LaneTree (h + 1)) :
    t.right.toListLE = t.toListLE.drop (32 * 2 ^ h) := by
  match t with
  | .node l r => rw [right, toListLE, List.drop_left' (length_toListLE l)]

theorem toListLE_quarter (p : LanePage) (q : Fin 4) :
    (LanePage.quarter p q).toListLE = (p.toListLE.drop (1024 * q.val)).take 1024 := by
  rw [← quarter_slice p.toListLE (length_toListLE p) q, LanePage.quarter]
  split <;> split <;> simp_all [toListLE_left, toListLE_right]

theorem chunk_eq (p : LanePage) (q : Fin 4) :
    LanePage.chunk p q = Blake3Chunk.ofListLE (LanePage.quarter p q).toListLE := by
  rw [LanePage.chunk, Blake3Chunk.ofListLE, leVal_toListLE]

theorem toListLE_chunk (p : LanePage) (q : Fin 4) :
    (LanePage.chunk p q).toListLE = (p.toListLE.drop (1024 * q.val)).take 1024 := by
  rw [chunk_eq, Blake3Chunk.toListLE_ofListLE _ (length_toListLE _), toListLE_quarter]

theorem lanes_length : ∀ {h : Nat} (t : LaneTree h), t.lanes.length = 2 ^ h
  | _, .leaf _ => rfl
  | _, .node l r => by
    rw [lanes, List.length_append, lanes_length l, lanes_length r, Nat.pow_succ]; omega

theorem toListLE_eq_flatMap : ∀ {h : Nat} (t : LaneTree h),
    t.toListLE = t.lanes.flatMap (fun w => unpack 32 w.toNat)
  | _, .leaf w => by simp [toListLE, lanes]
  | _, .node l r => by
    rw [toListLE, lanes, List.flatMap_append, toListLE_eq_flatMap l, toListLE_eq_flatMap r]

end Silmaril.Proofs.Machine.PageStorage.Lanes

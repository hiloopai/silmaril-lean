module

public import Silmaril.Prelude.Sector.Defs
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Sector.Thms`. -/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Prelude.Sector

open Silmaril Silmaril.KBytes

/-! ## Base-256 digits -/

theorem two_pow_4096 : (2 : Nat) ^ 4096 = 256 ^ 512 := by
  rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]

theorem pow256_pos (k : Nat) : 0 < 256 ^ k := Nat.pow_pos (by decide)

theorem leVal_lt : ∀ bs : List UInt8, leVal bs < 256 ^ bs.length
  | [] => by simp [leVal]
  | b :: bs => by
    have hb := b.toNat_lt
    have ih := leVal_lt bs
    simp only [leVal, List.length_cons, Nat.pow_succ]
    omega

theorem getElem_unpack : ∀ (k v j : Nat) (h : j < (unpack k v).length),
    (unpack k v)[j] = UInt8.ofNat (v / 256 ^ j)
  | 0, _, _, h => by simp [unpack] at h
  | k + 1, v, 0, _ => by simp [unpack]
  | k + 1, v, j + 1, h => by
    simp only [unpack, List.getElem_cons_succ]
    rw [getElem_unpack k (v / 256) j, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

theorem pow256_split {a b : Nat} (h : a ≤ b) : 256 ^ b = 256 ^ a * 256 ^ (b - a) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

theorem pow256_sub_succ {a b : Nat} (h : a < b) : 256 ^ (b - a) = 256 * 256 ^ (b - a - 1) := by
  have e : b - a = (b - a - 1) + 1 := by omega
  rw [e, Nat.pow_succ', Nat.add_sub_cancel]

/-- Two numbers give the same byte when they agree modulo 256. -/
theorem uint8_ofNat_eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat.inj
  simpa [UInt8.toNat_ofNat'] using h

theorem uint8_ofNat_toNat_add (b : UInt8) (x : Nat) : UInt8.ofNat (b.toNat + 256 * x) = b := by
  apply UInt8.toNat.inj
  have := b.toNat_lt
  simp only [UInt8.toNat_ofNat']
  omega

/-- Digit `j < i` of `lo + 256 ^ i * x` is digit `j` of `lo`. -/
theorem digit_lo {lo x i j : Nat} (hj : j < i) :
    UInt8.ofNat ((lo + 256 ^ i * x) / 256 ^ j) = UInt8.ofNat (lo / 256 ^ j) := by
  apply uint8_ofNat_eq
  rw [pow256_split (Nat.le_of_lt hj), pow256_sub_succ hj, Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (pow256_pos j), Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Digit `j ≥ i` of `lo + 256 ^ i * x` with `lo < 256 ^ i` is digit `j - i` of `x`. -/
theorem div_hi {lo x i j : Nat} (hlo : lo < 256 ^ i) (hj : i ≤ j) :
    (lo + 256 ^ i * x) / 256 ^ j = x / 256 ^ (j - i) := by
  rw [pow256_split hj, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow256_pos i),
    Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Digit `j < i` of `v % 256 ^ i` is digit `j` of `v`. -/
theorem digit_mod {v i j : Nat} (hj : j < i) :
    UInt8.ofNat (v % 256 ^ i / 256 ^ j) = UInt8.ofNat (v / 256 ^ j) := by
  apply uint8_ofNat_eq
  rw [pow256_split (Nat.le_of_lt hj), Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact ⟨_, pow256_sub_succ hj⟩

/-! ## Lexicographic order of big-endian digits -/

theorem leVal_reverse_cons (x : UInt8) (xs : List UInt8) :
    leVal (x :: xs).reverse = leVal xs.reverse + 256 ^ xs.length * x.toNat := by
  rw [List.reverse_cons, leVal_append, List.length_reverse]
  simp [leVal]

/-- On lists of one length, the lexicographic order is the order of the big-endian values. -/
theorem lt_iff_leVal_reverse_lt : ∀ (xs ys : List UInt8), xs.length = ys.length →
    (xs < ys ↔ leVal xs.reverse < leVal ys.reverse)
  | [], [], _ => by simp [List.not_lt_nil, leVal]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have hl : xs.length = ys.length := by simpa using h
    have hA := leVal_lt xs.reverse
    have hB := leVal_lt ys.reverse
    rw [List.length_reverse, hl] at hA
    rw [List.length_reverse] at hB
    rw [List.cons_lt_cons_iff, lt_iff_leVal_reverse_lt xs ys hl, leVal_reverse_cons,
      leVal_reverse_cons, hl, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
    generalize leVal xs.reverse = A at *
    generalize leVal ys.reverse = B at *
    generalize 256 ^ ys.length = P at *
    have mono : ∀ {a b : Nat}, a < b → P * a + P ≤ P * b := fun {a b} hab => by
      have := Nat.mul_le_mul_left P hab
      rwa [Nat.mul_succ] at this
    constructor
    · rintro (hxy | ⟨hxy, hAB⟩)
      · have := mono hxy; omega
      · rw [hxy]; omega
    · intro hlt
      rcases Nat.lt_trichotomy x.toNat y.toNat with hxy | hxy | hxy
      · exact Or.inl hxy
      · rw [hxy] at hlt; exact Or.inr ⟨hxy, by omega⟩
      · have := mono hxy; omega

/-! ## Sectors -/

namespace Sector

open Silmaril.Sector

theorem ofNatWrap_val (n : Nat) : (ofNatWrap n).val = n % 2 ^ 4096 := rfl

theorem ofNatWrap_of_lt {n : Nat} (h : n < 2 ^ 4096) : (ofNatWrap n).val = n := by
  rw [ofNatWrap_val, Nat.mod_eq_of_lt h]

theorem ofBytesLE_val (v : Vector UInt8 512) : (ofBytesLE v).val = leVal v.toList := by
  apply ofNatWrap_of_lt
  have := leVal_lt v.toList
  rwa [Vector.length_toList, ← two_pow_4096] at this

theorem setByte_lt (s : Sector) (i : Fin 512) (b : UInt8) :
    s.val % 256 ^ i.val + 256 ^ i.val * (b.toNat + 256 * (s.val / 256 ^ (i.val + 1)))
      < 2 ^ 4096 := by
  have hi := i.isLt
  have hs := s.isLt
  have hb := b.toNat_lt
  rw [two_pow_4096] at hs ⊢
  have hlo := Nat.mod_lt s.val (pow256_pos i.val)
  have hhi : s.val / 256 ^ (i.val + 1) < 256 ^ (511 - i.val) := by
    rw [Nat.div_lt_iff_lt_mul (pow256_pos _), ← Nat.pow_add]
    rwa [show 511 - i.val + (i.val + 1) = 512 by omega]
  have hmid : b.toNat + 256 * (s.val / 256 ^ (i.val + 1)) + 1 ≤ 256 ^ (512 - i.val) := by
    rw [show 512 - i.val = (511 - i.val) + 1 by omega, Nat.pow_succ (n := 256) (m := 511 - i.val)]
    have h1 : 256 * (s.val / 256 ^ (i.val + 1) + 1) ≤ 256 * 256 ^ (511 - i.val) :=
      Nat.mul_le_mul_left _ hhi
    rw [Nat.mul_comm (256 ^ (511 - i.val))]
    omega
  have h2 : 256 ^ i.val * (b.toNat + 256 * (s.val / 256 ^ (i.val + 1)) + 1)
      ≤ 256 ^ i.val * 256 ^ (512 - i.val) := Nat.mul_le_mul_left _ hmid
  rw [← Nat.pow_add, show i.val + (512 - i.val) = 512 by omega, Nat.mul_add, Nat.mul_one] at h2
  omega

theorem setByte_val (s : Sector) (i : Fin 512) (b : UInt8) :
    (setByte s i b).val =
      s.val % 256 ^ i.val + 256 ^ i.val * (b.toNat + 256 * (s.val / 256 ^ (i.val + 1))) :=
  ofNatWrap_of_lt (setByte_lt s i b)

theorem length_toListLE (s : Sector) : (toListLE s).length = 512 := length_unpack _ _

theorem toList_toBytesLE (s : Sector) : (toBytesLE s).toList = toListLE s := by
  simp [toBytesLE, Vector.toList]

theorem getElem_toListLE (s : Sector) (i : Nat) (h : i < (toListLE s).length) :
    (toListLE s)[i] = getByte s ⟨i, by rwa [length_toListLE] at h⟩ :=
  getElem_unpack 512 s.val i h

theorem getElem_toBytesLE (s : Sector) (i : Nat) (h : i < 512) :
    (toBytesLE s)[i] = getByte s ⟨i, h⟩ := by
  rw [← Vector.getElem_toList (by simpa using h)]
  simp only [toList_toBytesLE]
  exact getElem_toListLE s i _

theorem ext_val {s t : Sector} (h : s.val = t.val) : s = t := by
  cases s; cases t; cases h; rfl

theorem ofBytesLE_toBytesLE (s : Sector) : ofBytesLE (toBytesLE s) = s := by
  apply ext_val
  rw [ofBytesLE_val, toList_toBytesLE, toListLE, leVal_unpack, ← two_pow_4096,
    Nat.mod_eq_of_lt s.isLt]

theorem toBytesLE_ofBytesLE (v : Vector UInt8 512) : toBytesLE (ofBytesLE v) = v := by
  apply Vector.toList_inj.mp
  rw [toList_toBytesLE, toListLE, ofBytesLE_val]
  have := unpack_leVal v.toList
  rwa [Vector.length_toList] at this

theorem ext_getByte {s t : Sector} (h : ∀ i, getByte s i = getByte t i) : s = t := by
  rw [← ofBytesLE_toBytesLE s, ← ofBytesLE_toBytesLE t]
  congr 1
  ext i hi
  rw [getElem_toBytesLE, getElem_toBytesLE, h]

theorem getByte_setByte_self (s : Sector) (i : Fin 512) (b : UInt8) :
    getByte (setByte s i b) i = b := by
  rw [getByte, setByte_val, div_hi (Nat.mod_lt _ (pow256_pos _)) (Nat.le_refl _), Nat.sub_self,
    Nat.pow_zero, Nat.div_one, uint8_ofNat_toNat_add]

theorem getByte_setByte_of_ne (s : Sector) {i j : Fin 512} (h : i ≠ j) (b : UInt8) :
    getByte (setByte s i b) j = getByte s j := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rw [getByte, getByte, setByte_val]
  rcases Nat.lt_or_gt_of_ne hne with hij | hij
  · -- `j` is above `i`
    rw [div_hi (Nat.mod_lt _ (pow256_pos _)) (Nat.le_of_lt hij)]
    have e : (b.toNat + 256 * (s.val / 256 ^ (i.val + 1))) / 256 = s.val / 256 ^ (i.val + 1) := by
      have := b.toNat_lt; omega
    rw [pow256_sub_succ hij, ← Nat.div_div_eq_div_mul, e, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show i.val + 1 + (j.val - i.val - 1) = j.val by omega]
  · -- `j` is below `i`
    rw [digit_lo hij, digit_mod hij]

theorem setByte_getByte (s : Sector) (i : Fin 512) : setByte s i (getByte s i) = s := by
  apply ext_getByte
  intro j
  by_cases h : i = j
  · subst h; exact getByte_setByte_self s i _
  · exact getByte_setByte_of_ne s h _

theorem setByte_setByte (s : Sector) (i : Fin 512) (b c : UInt8) :
    setByte (setByte s i b) i c = setByte s i c := by
  apply ext_getByte
  intro j
  by_cases h : i = j
  · subst h; rw [getByte_setByte_self, getByte_setByte_self]
  · rw [getByte_setByte_of_ne _ h, getByte_setByte_of_ne _ h, getByte_setByte_of_ne _ h]

theorem toBytesLE_setByte (s : Sector) (i : Fin 512) (b : UInt8) :
    toBytesLE (setByte s i b) = (toBytesLE s).set i b := by
  ext j hj
  rw [getElem_toBytesLE, Vector.getElem_set]
  split
  · rename_i h
    have : i = ⟨j, hj⟩ := Fin.ext h
    subst this; exact getByte_setByte_self s _ b
  · rename_i h
    rw [getElem_toBytesLE]
    exact getByte_setByte_of_ne s (fun e => h (congrArg Fin.val e)) b

/-! ### Big-endian bytes -/

theorem toList_toBytesBE (s : Sector) : (toBytesBE s).toList = toListBE s := by
  simp [toBytesBE, Vector.toList]

theorem toBytesBE_eq_reverse (s : Sector) : toBytesBE s = (toBytesLE s).reverse := by
  apply Vector.toList_inj.mp
  rw [Vector.toList_reverse, toList_toBytesLE]
  simp [toBytesBE, toListBE, Vector.toList]

theorem ofBytesBE_eq (v : Vector UInt8 512) : ofBytesBE v = ofBytesLE v.reverse := by
  rw [ofBytesBE, ofBytesLE, Vector.toList_reverse]

theorem ofBytesBE_toBytesBE (s : Sector) : ofBytesBE (toBytesBE s) = s := by
  rw [ofBytesBE_eq, toBytesBE_eq_reverse, Vector.reverse_reverse, ofBytesLE_toBytesLE]

theorem toBytesBE_ofBytesBE (v : Vector UInt8 512) : toBytesBE (ofBytesBE v) = v := by
  rw [ofBytesBE_eq, toBytesBE_eq_reverse, toBytesLE_ofBytesLE, Vector.reverse_reverse]

theorem getElem_toBytesBE (s : Sector) (i : Nat) (h : i < 512) :
    (toBytesBE s)[i] = getByte s ⟨511 - i, by omega⟩ := by
  rw [toBytesBE_eq_reverse, Vector.getElem_reverse, getElem_toBytesLE]

theorem leVal_reverse_toListBE (s : Sector) : leVal (toListBE s).reverse = s.val := by
  rw [toListBE, List.reverse_reverse, toListLE, leVal_unpack, ← two_pow_4096,
    Nat.mod_eq_of_lt s.isLt]

theorem lt_iff_toListBE_lt (s t : Sector) : s < t ↔ toListBE s < toListBE t := by
  rw [lt_iff_leVal_reverse_lt _ _ (by simp [toListBE, length_toListLE]),
    leVal_reverse_toListBE, leVal_reverse_toListBE]
  rfl

/-! ### Checked list constructors -/

theorem ofListLE?_eq_none_iff (bs : List UInt8) : ofListLE? bs = none ↔ bs.length ≠ 512 := by
  unfold ofListLE?
  split <;> simp_all

theorem toListLE_of_ofListLE?_eq_some {bs : List UInt8} {s : Sector}
    (h : ofListLE? bs = some s) : toListLE s = bs := by
  unfold ofListLE? at h
  split at h
  · rename_i hlen
    cases h
    have := congrArg Vector.toList (toBytesLE_ofBytesLE ⟨bs.toArray, by simpa using hlen⟩)
    rw [toList_toBytesLE] at this
    simpa [Vector.toList] using this
  · cases h

theorem ofListLE?_toListLE (s : Sector) : ofListLE? (toListLE s) = some s := by
  unfold ofListLE?
  rw [dite_eq_left (length_toListLE s)]
  exact congrArg some (ofBytesLE_toBytesLE s)

theorem ofListLE?_eq_some_iff (bs : List UInt8) (s : Sector) :
    ofListLE? bs = some s ↔ toListLE s = bs :=
  ⟨toListLE_of_ofListLE?_eq_some, fun h => h ▸ ofListLE?_toListLE s⟩

/-! ### Checked and wrapping numbers -/

theorem ofNat?_eq_some_iff (n : Nat) (s : Sector) : ofNat? n = some s ↔ s.val = n := by
  unfold ofNat?
  split
  · constructor
    · intro h; cases h; rfl
    · intro h; exact congrArg some (ext_val h.symm)
  · rename_i hn
    simp only [reduceCtorEq, false_iff]
    intro h; exact hn (h ▸ s.isLt)

theorem ofNat?_eq_none_iff (n : Nat) : ofNat? n = none ↔ 2 ^ 4096 ≤ n := by
  unfold ofNat?
  split <;> simp_all <;> omega

theorem ofNat?_val (s : Sector) : ofNat? s.val = some s := (ofNat?_eq_some_iff _ _).mpr rfl

theorem ofNatWrap_val_self (s : Sector) : ofNatWrap s.val = s := ext_val (ofNatWrap_of_lt s.isLt)

/-! ### Zero -/

theorem getByte_zero (i : Fin 512) : getByte zero i = 0 := by
  simp [getByte, zero]

theorem toBytesLE_zero : toBytesLE zero = Vector.replicate 512 0 := by
  ext i hi
  rw [getElem_toBytesLE, getByte_zero, Vector.getElem_replicate]

theorem getByte_toNat (s : Sector) (i : Fin 512) :
    (getByte s i).toNat = s.val / 256 ^ i.val % 256 := by
  simp [getByte, UInt8.toNat_ofNat']

end Sector

end Silmaril.Proofs.Prelude.Sector

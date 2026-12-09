module

public import Silmaril.Prelude.Sector.Page.Defs
import Silmaril.Proofs.Prelude.Sector.Basic
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Sector.Page.Thms`. -/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Proofs.Prelude.Sector.Page

open Silmaril Silmaril.KBytes Silmaril.Blake3Page
open Silmaril.Proofs.Prelude.Sector (two_pow_4096 pow256_pos getElem_unpack digit_mod leVal_lt
  lt_iff_leVal_reverse_lt)

/-! ## Digits -/

theorem two_pow_8192 : (2 : Nat) ^ 8192 = 2 ^ 4096 * 2 ^ 4096 := by
  rw [← Nat.pow_add]

theorem unpack_mod_pow (k v : Nat) : unpack k (v % 256 ^ k) = unpack k v := by
  apply List.ext_getElem (by simp [length_unpack])
  intro j h1 h2
  rw [getElem_unpack, getElem_unpack]
  exact digit_mod (by simpa [length_unpack] using h1)

theorem unpack_add (a b v : Nat) : unpack (a + b) v = unpack a v ++ unpack b (v / 256 ^ a) := by
  apply List.ext_getElem (by simp [length_unpack])
  intro j h1 h2
  rw [List.getElem_append, getElem_unpack]
  split
  · rw [getElem_unpack]
  · rename_i hj
    simp only [length_unpack] at hj
    rw [getElem_unpack, Nat.div_div_eq_div_mul, ← Nat.pow_add, length_unpack,
      Nat.add_sub_cancel' (by omega)]

/-! ## Pages -/

theorem ext {p q : Blake3Page} (h₁ : p.first = q.first) (h₂ : p.second = q.second) : p = q := by
  cases p; cases q; cases h₁; cases h₂; rfl

theorem toNat_lt (p : Blake3Page) : p.toNat < 2 ^ 8192 := by
  have hf := p.first.isLt
  have hs := p.second.isLt
  have : 2 ^ 4096 * p.second.val + 2 ^ 4096 ≤ 2 ^ 4096 * 2 ^ 4096 := by
    have := Nat.mul_le_mul_left (2 ^ 4096) hs
    rwa [Nat.mul_succ] at this
  rw [toNat, two_pow_8192]
  omega

theorem ofNatWrap_first (n : Nat) : (ofNatWrap n).first.val = n % 2 ^ 4096 := rfl

theorem ofNatWrap_second (n : Nat) : (ofNatWrap n).second.val = n / 2 ^ 4096 % 2 ^ 4096 := rfl

theorem toNat_ofNatWrap (n : Nat) : (ofNatWrap n).toNat = n % 2 ^ 8192 := by
  rw [toNat, ofNatWrap_first, ofNatWrap_second, two_pow_8192, Nat.mod_mul]

theorem ofNatWrap_toNat (p : Blake3Page) : ofNatWrap p.toNat = p := by
  have hf := p.first.isLt
  apply ext
  · apply Proofs.Prelude.Sector.Sector.ext_val
    rw [ofNatWrap_first, toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  · apply Proofs.Prelude.Sector.Sector.ext_val
    rw [ofNatWrap_second, toNat, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hf, Nat.zero_add, Nat.mod_eq_of_lt p.second.isLt]

theorem toNat_injective {p q : Blake3Page} (h : p.toNat = q.toNat) : p = q := by
  rw [← ofNatWrap_toNat p, h, ofNatWrap_toNat]

theorem ofNat?_eq_some_iff (n : Nat) (p : Blake3Page) : ofNat? n = some p ↔ p.toNat = n := by
  unfold ofNat?
  split
  · rename_i hn
    constructor
    · intro h; cases h; rw [toNat_ofNatWrap, Nat.mod_eq_of_lt hn]
    · intro h; rw [← h, ofNatWrap_toNat]
  · rename_i hn
    simp only [reduceCtorEq, false_iff]
    intro h; exact hn (h ▸ toNat_lt p)

theorem ofNat?_eq_none_iff (n : Nat) : ofNat? n = none ↔ 2 ^ 8192 ≤ n := by
  unfold ofNat?
  split <;> simp_all <;> omega

/-! ### Bytes -/

theorem length_toListLE (p : Blake3Page) : (toListLE p).length = 1024 := by
  simp [toListLE, Sector.toListLE, length_unpack]

theorem toList_toBytes (p : Blake3Page) : (toBytes p).toList = toListLE p := by
  simp [toBytes, Vector.toList]

theorem leVal_toListLE_sector (s : Sector) : leVal s.toListLE = s.val := by
  rw [Sector.toListLE, leVal_unpack, ← two_pow_4096, Nat.mod_eq_of_lt s.isLt]

theorem toNat_eq_leVal (p : Blake3Page) : p.toNat = leVal (toListLE p) := by
  rw [toListLE, leVal_append, leVal_toListLE_sector, leVal_toListLE_sector,
    Proofs.Prelude.Sector.Sector.length_toListLE, ← two_pow_4096]
  rfl

theorem toListLE_eq_unpack (p : Blake3Page) : toListLE p = unpack 1024 p.toNat := by
  have := unpack_leVal (toListLE p)
  rw [length_toListLE] at this
  rw [toNat_eq_leVal, this]

theorem toListLE_ofNatWrap (n : Nat) : toListLE (ofNatWrap n) = unpack 1024 n := by
  rw [toListLE_eq_unpack, toNat_ofNatWrap, show (2 : Nat) ^ 8192 = 256 ^ 1024 by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul], unpack_mod_pow]

theorem ofBytes_toBytes (p : Blake3Page) : ofBytes (toBytes p) = p := by
  rw [ofBytes, toList_toBytes, ← toNat_eq_leVal, ofNatWrap_toNat]

theorem toBytes_ofBytes (v : Vector UInt8 1024) : toBytes (ofBytes v) = v := by
  apply Vector.toList_inj.mp
  rw [toList_toBytes, ofBytes, toListLE_ofNatWrap]
  have := unpack_leVal v.toList
  rwa [Vector.length_toList] at this

theorem ofList?_eq_some_iff (bs : List UInt8) (p : Blake3Page) :
    ofList? bs = some p ↔ toListLE p = bs := by
  unfold ofList?
  split
  · rename_i hlen
    have hbs : unpack 1024 (leVal bs) = bs := by
      have := unpack_leVal bs; rwa [hlen] at this
    constructor
    · intro h; cases h; rw [toListLE_ofNatWrap, hbs]
    · intro h
      rw [← h, ← toNat_eq_leVal, ofNatWrap_toNat]
  · rename_i hlen
    simp only [reduceCtorEq, false_iff]
    intro h; exact hlen (h ▸ length_toListLE p)

theorem getByte_eq_getElem (p : Blake3Page) (i : Fin 1024) (h : i.val < (toListLE p).length) :
    getByte p i = (toListLE p)[i.val] := by
  have hf := Proofs.Prelude.Sector.Sector.length_toListLE p.first
  show _ = (p.first.toListLE ++ p.second.toListLE)[i.val]'(by simpa [toListLE] using h)
  unfold getByte
  split
  · rename_i hi
    rw [List.getElem_append_left (by omega), Proofs.Prelude.Sector.Sector.getElem_toListLE]
  · rename_i hi
    rw [List.getElem_append_right (by omega), Proofs.Prelude.Sector.Sector.getElem_toListLE]
    simp only [hf]

theorem getByte_eq (p : Blake3Page) (i : Fin 1024) :
    getByte p i = UInt8.ofNat (p.toNat / 256 ^ i.val) := by
  rw [getByte_eq_getElem p i (by rw [length_toListLE]; exact i.isLt)]
  simp only [toListLE_eq_unpack]
  rw [getElem_unpack]

theorem ext_getByte {p q : Blake3Page} (h : ∀ i, getByte p i = getByte q i) : p = q := by
  apply toNat_injective
  rw [toNat_eq_leVal, toNat_eq_leVal]
  congr 1
  apply List.ext_getElem (by rw [length_toListLE, length_toListLE])
  intro j h1 h2
  have hj : j < 1024 := by rwa [length_toListLE] at h1
  have := h ⟨j, hj⟩
  rwa [getByte_eq_getElem p _ h1, getByte_eq_getElem q _ h2] at this

theorem getByte_setByte_self (p : Blake3Page) (i : Fin 1024) (b : UInt8) :
    getByte (setByte p i b) i = b := by
  unfold setByte getByte
  split <;> simp_all [Proofs.Prelude.Sector.Sector.getByte_setByte_self]

theorem getByte_setByte_of_ne (p : Blake3Page) {i j : Fin 1024} (h : i ≠ j) (b : UInt8) :
    getByte (setByte p i b) j = getByte p j := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold setByte getByte
  by_cases hi : i.val < 512 <;> by_cases hj : j.val < 512
  · simp only [hi, hj, ↓reduceDIte]
    exact Proofs.Prelude.Sector.Sector.getByte_setByte_of_ne _
      (fun e => hne (by simpa using congrArg Fin.val e)) b
  · simp only [hi, hj, ↓reduceDIte]
  · simp only [hi, hj, ↓reduceDIte]
  · simp only [hi, hj, ↓reduceDIte]
    exact Proofs.Prelude.Sector.Sector.getByte_setByte_of_ne _
      (fun e => hne (by have := congrArg Fin.val e; simp at this; omega)) b

/-! ### Order -/

/-- `a + B * x < c + B * y` with `a, c < B` is lexicographic on `(x, a)` against `(y, c)`. -/
theorem lex_lt {B a c x y : Nat} (ha : a < B) (hc : c < B) :
    a + B * x < c + B * y ↔ x < y ∨ (x = y ∧ a < c) := by
  have mono : ∀ {u v : Nat}, u < v → B * u + B ≤ B * v := fun {u v} huv => by
    have := Nat.mul_le_mul_left B huv
    rwa [Nat.mul_succ] at this
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
    · exact Or.inl hxy
    · subst hxy; exact Or.inr ⟨rfl, by omega⟩
    · have := mono hxy; omega
  · rintro (hxy | ⟨rfl, hac⟩)
    · have := mono hxy; omega
    · omega

theorem lt_iff_lex (p q : Blake3Page) :
    p < q ↔ p.second < q.second ∨ (p.second = q.second ∧ p.first < q.first) := by
  show p.toNat < q.toNat ↔ p.second.val < q.second.val ∨ _
  rw [toNat, toNat, lex_lt p.first.isLt q.first.isLt]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Proofs.Prelude.Sector.Sector.ext_val h₁, h₂⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨congrArg Sector.val h₁, h₂⟩

theorem toListBE_reverse (p : Blake3Page) : (toListBE p).reverse = toListLE p := by
  simp [toListBE, toListLE, Sector.toListBE]

theorem lt_iff_toListBE_lt (p q : Blake3Page) : p < q ↔ toListBE p < toListBE q := by
  have hlen : ∀ r : Blake3Page, (toListBE r).length = 1024 := fun r => by
    rw [← List.length_reverse, toListBE_reverse, length_toListLE]
  rw [lt_iff_leVal_reverse_lt _ _ (by rw [hlen, hlen]),
    toListBE_reverse, toListBE_reverse, ← toNat_eq_leVal, ← toNat_eq_leVal]
  rfl

end Silmaril.Proofs.Prelude.Sector.Page

module

public import Silmaril.Prelude.Sector.Page.Defs
public import Silmaril.Prelude.Sector.Thms
import Silmaril.Proofs.Prelude.Sector.Page

/-! # BLAKE3 pages: theorems

The page's number, bytes and order agree: `toNat` is the little-endian value of the 1024 bytes
in stream order, byte `i` is its base-256 digit `i`, and `<` is lexicographic on
`(second, first)` and `memcmp` on the big-endian bytes. Proofs are in
`Silmaril.Proofs.Prelude.Sector.Page`.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Blake3Page

/-! ## Extensionality -/

@[ext] theorem ext {p q : Blake3Page} (h₁ : p.first = q.first) (h₂ : p.second = q.second) :
    p = q :=
  Proofs.Prelude.Sector.Page.ext h₁ h₂

/-- Two pages are equal when all their bytes are. -/
theorem ext_getByte {p q : Blake3Page} (h : ∀ i, getByte p i = getByte q i) : p = q :=
  Proofs.Prelude.Sector.Page.ext_getByte h

/-! ## Numbers -/

theorem toNat_lt (p : Blake3Page) : p.toNat < 2 ^ 8192 := Proofs.Prelude.Sector.Page.toNat_lt p

theorem toNat_injective : Function.Injective toNat := fun _ _ =>
  Proofs.Prelude.Sector.Page.toNat_injective

@[simp] theorem ofNatWrap_toNat (p : Blake3Page) : ofNatWrap p.toNat = p :=
  Proofs.Prelude.Sector.Page.ofNatWrap_toNat p

theorem toNat_ofNatWrap (n : Nat) : (ofNatWrap n).toNat = n % 2 ^ 8192 :=
  Proofs.Prelude.Sector.Page.toNat_ofNatWrap n

/-- The checked constructor succeeds exactly on the number of its result. -/
theorem ofNat?_eq_some_iff (n : Nat) (p : Blake3Page) : ofNat? n = some p ↔ p.toNat = n :=
  Proofs.Prelude.Sector.Page.ofNat?_eq_some_iff n p

/-- The checked constructor fails exactly from `2 ^ 8192` on. -/
theorem ofNat?_eq_none_iff (n : Nat) : ofNat? n = none ↔ 2 ^ 8192 ≤ n :=
  Proofs.Prelude.Sector.Page.ofNat?_eq_none_iff n

/-! ## Bytes: agreement with the 1024-byte little-endian number -/

theorem length_toListLE (p : Blake3Page) : (toListLE p).length = 1024 :=
  Proofs.Prelude.Sector.Page.length_toListLE p

theorem toList_toBytes (p : Blake3Page) : (toBytes p).toList = toListLE p :=
  Proofs.Prelude.Sector.Page.toList_toBytes p

/-- The page's number is the little-endian value of its bytes in stream order. -/
theorem toNat_eq_leVal (p : Blake3Page) : p.toNat = KBytes.leVal (toListLE p) :=
  Proofs.Prelude.Sector.Page.toNat_eq_leVal p

/-- The bytes in stream order are the 1024 base-256 digits of the number. -/
theorem toListLE_eq_unpack (p : Blake3Page) : toListLE p = KBytes.unpack 1024 p.toNat :=
  Proofs.Prelude.Sector.Page.toListLE_eq_unpack p

/-- Byte `i` is base-256 digit `i` of the page's number, as `Sector.getByte` is for a sector. -/
theorem getByte_eq (p : Blake3Page) (i : Fin 1024) :
    getByte p i = UInt8.ofNat (p.toNat / 256 ^ i.val) :=
  Proofs.Prelude.Sector.Page.getByte_eq p i

theorem getByte_eq_getElem (p : Blake3Page) (i : Fin 1024) (h : i.val < (toListLE p).length) :
    getByte p i = (toListLE p)[i.val] :=
  Proofs.Prelude.Sector.Page.getByte_eq_getElem p i h

@[simp] theorem ofBytes_toBytes (p : Blake3Page) : ofBytes (toBytes p) = p :=
  Proofs.Prelude.Sector.Page.ofBytes_toBytes p

@[simp] theorem toBytes_ofBytes (v : Vector UInt8 1024) : toBytes (ofBytes v) = v :=
  Proofs.Prelude.Sector.Page.toBytes_ofBytes v

/-- The checked list constructor succeeds exactly on the bytes of its result. -/
theorem ofList?_eq_some_iff (bs : List UInt8) (p : Blake3Page) :
    ofList? bs = some p ↔ toListLE p = bs :=
  Proofs.Prelude.Sector.Page.ofList?_eq_some_iff bs p

/-- The page's bytes are its sectors' little-endian bytes, `first` then `second`. -/
theorem toListLE_eq (p : Blake3Page) :
    toListLE p = p.first.toListLE ++ p.second.toListLE := rfl

/-- Byte `r` of the first sector is byte `r` of the 1024-byte page. -/
theorem getByte_first (p : Blake3Page) (r : Fin 512) :
    p.first.getByte r = p.getByte ⟨r.val, by omega⟩ := by
  simp [getByte]

/-- Byte `r` of the second sector is byte `512 + r` of the 1024-byte page. -/
theorem getByte_second (p : Blake3Page) (r : Fin 512) :
    p.second.getByte r = p.getByte ⟨512 + r.val, by omega⟩ := by
  simp [getByte, Nat.not_lt_of_ge (by omega : 512 ≤ 512 + r.val)]

/-! ## Byte update -/

@[simp] theorem getByte_setByte_self (p : Blake3Page) (i : Fin 1024) (b : UInt8) :
    getByte (setByte p i b) i = b :=
  Proofs.Prelude.Sector.Page.getByte_setByte_self p i b

theorem getByte_setByte_of_ne (p : Blake3Page) {i j : Fin 1024} (h : i ≠ j) (b : UInt8) :
    getByte (setByte p i b) j = getByte p j :=
  Proofs.Prelude.Sector.Page.getByte_setByte_of_ne p h b

/-! ## Order -/

theorem lt_iff (p q : Blake3Page) : p < q ↔ p.toNat < q.toNat := Iff.rfl

theorem le_iff (p q : Blake3Page) : p ≤ q ↔ p.toNat ≤ q.toNat := Iff.rfl

theorem compare_eq (p q : Blake3Page) : compare p q = compare p.toNat q.toNat := rfl

/-- The order is lexicographic on `(second, first)` with the sector order. -/
theorem lt_iff_lex (p q : Blake3Page) :
    p < q ↔ p.second < q.second ∨ (p.second = q.second ∧ p.first < q.first) :=
  Proofs.Prelude.Sector.Page.lt_iff_lex p q

/-- The order is `memcmp` order of the big-endian bytes. -/
theorem lt_iff_toListBE_lt (p q : Blake3Page) : p < q ↔ toListBE p < toListBE q :=
  Proofs.Prelude.Sector.Page.lt_iff_toListBE_lt p q

end Silmaril.Blake3Page

module

public import Silmaril.Machine.Page.Bytes.Defs

/-! # Proofs: `Machine.Page` byte materializers

Implementation proofs for `Silmaril.Machine.Page.Bytes.Thms`.

## Contents

* `ofFun_readFin` — `Page.ofFun f` reads `f i` at every `Fin`-index.
* `toList_length` — `p.toList.length = 2^h`.
* `toList_readFin` — `p.toList[i.val] = p.readFin i`.
* `ofList_readFin` — `(Page.ofList l hl).readFin i = l[i.val]`.
* `toList_ofList` — `(Page.ofList l hl).toList = l`.
* `toByteArray_size` — `(p.toByteArray).size = 2^h`.
* `toByteArray_readFin` — `(p.toByteArray)[i.val] = p.readFin i`.
* `toKBytesPage_toList` — `p.toKBytesPage.bytes.toList = p.toList`.
* `toKBytesPage_readFin` — `UInt8.ofNat (p.toKBytesPage.bytes.byte i.val) = p.readFin i`.
* `toPage_readFin` — `(k.toPage).readFin i = UInt8.ofNat (k.bytes.byte i.val)`.
* `toPage_toKBytesPage_readFin` — `(p.toKBytesPage.toPage).readFin i = p.readFin i`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page.Bytes

open Silmaril Silmaril.Machine.Page

set_option linter.dupNamespace false

/-! ## ofFun roundtrip -/

/-- `Page.ofFun f` reads `f i` at index `i`: the constructive encoder is a right-inverse of
`readFin`. Follows directly from `toPageVal_toPage`. -/
theorem ofFun_readFin {h : Nat} (f : Fin (2 ^ h) → UInt8) (i : Fin (2 ^ h)) :
    (Page.ofFun f).readFin i = f i :=
  congrFun (toPageVal_toPage f) i

/-! ## toList length -/

/-- `p.toList` has exactly `2^h` elements. -/
theorem toList_length : ∀ {h : Nat} (p : Page h), p.toList.length = 2 ^ h
  | _, .uniform b => by simp [Page.toList]
  | h + 1, .branch l r => by
      simp only [Page.toList, List.length_append, toList_length l, toList_length r]
      have := _pageBytes_succ h; omega

/-! ## toList/read correspondence -/

/-- Internal: `p.toList[i]? = some (p.read i)` for `i < 2^h`. Used to derive
`toList_readFin` and (via `toKBytesPage_toList`) the KBytesPage roundtrip. -/
private theorem toList_getElem? : ∀ {h : Nat} (p : Page h) (i : Nat) (_hi_lt : i < 2 ^ h),
    p.toList[i]? = some (p.read i)
  | _, .uniform b, i, _hi => by
      simp [Page.toList, _hi, Page.read]
  | h + 1, .branch l r, i, _hi_lt => by
      simp only [Page.toList, Page.read]
      split_ifs with hlt
      · rw [List.getElem?_append_left (by rw [toList_length]; exact hlt)]
        exact toList_getElem? l i hlt
      · have hge : l.toList.length ≤ i := by rw [toList_length]; omega
        have hsub : i - 2 ^ h < 2 ^ h := by have := _pageBytes_succ h; omega
        rw [List.getElem?_append_right hge, toList_length]
        exact toList_getElem? r (i - 2 ^ h) hsub

/-- `p.toList[i.val] = p.readFin i`. The list encoder and `readFin` agree at every index. -/
theorem toList_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    p.toList[i.val]'(Nat.lt_of_lt_of_eq i.isLt (toList_length p).symm) = p.readFin i := by
  have hget := toList_getElem? p i.val i.isLt
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.isLt (toList_length p).symm)] at hget
  exact Option.some.inj hget

/-! ## ofList roundtrip -/

/-- `(Page.ofList l hl).readFin i = l[i.val]`. -/
theorem ofList_readFin {h : Nat} (l : List UInt8) (hl : l.length = 2 ^ h) (i : Fin (2 ^ h)) :
    (Page.ofList l hl).readFin i = l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm) :=
  ofFun_readFin _ i

/-- `(Page.ofList l hl).toList = l`. Decoding the list encoding is the identity. -/
theorem toList_ofList {h : Nat} (l : List UInt8) (hl : l.length = 2 ^ h) :
    (Page.ofList l hl).toList = l := by
  apply List.ext_getElem (by rw [toList_length, hl])
  intro i hi1 hi2
  have hi : i < 2 ^ h := Nat.lt_of_lt_of_eq hi1 (toList_length _)
  have key := toList_readFin (Page.ofList l hl) ⟨i, hi⟩
  rw [ofList_readFin] at key
  exact key

/-! ## ByteArray encoder -/

/-- The encoded byte array has exactly `2^h` bytes. -/
theorem toByteArray_size {h : Nat} (p : Page h) : p.toByteArray.size = 2 ^ h := by
  simp [Page.toByteArray, ByteArray.size, Array.size, toList_length]

/-- The byte array reads identically to `readFin`. -/
theorem toByteArray_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    p.toByteArray[i.val]'(Nat.lt_of_lt_of_eq i.isLt (toByteArray_size p).symm) = p.readFin i := by
  simp only [Page.toByteArray, ByteArray.getElem_eq_getElem_data]
  exact toList_readFin p i

/-! ## ByteArray decoder -/

/-- `(Page.ofByteArray a ha).readFin i = a[i.val]`. Decoding reads the original byte. -/
theorem ofByteArray_readFin {h : Nat} (a : ByteArray) (ha : a.size = 2 ^ h) (i : Fin (2 ^ h)) :
    (Page.ofByteArray a ha).readFin i = a[i.val]'(Nat.lt_of_lt_of_eq i.isLt ha.symm) :=
  ofFun_readFin _ i

/-! ## KBytesPage encoder: toList correspondence -/

/-- Internal: `(_uniformToKBytesNz h b).bytes.toList = List.replicate (2^h) b`. -/
private theorem _uniformToKBytesNz_toList : ∀ (h : Nat) (b : UInt8),
    (_uniformToKBytesNz h b).bytes.toList = List.replicate (2 ^ h) b
  | 0, b => by
      simp only [_uniformToKBytesNz, KBytes.toList, KBytes.unpack]
      simp [UInt8.ofNat_toNat]
  | h + 1, b => by
      simp only [_uniformToKBytesNz]
      rw [KBytes.toList_append, _uniformToKBytesNz_toList h b, List.replicate_append_replicate]
      congr 1
      have := _pageBytes_succ h; omega

/-- `uniformToKBytes h b` encodes all-`b` bytes: `bytes.toList = List.replicate (2^h) b`. -/
private theorem uniformToKBytes_toList (h : Nat) (b : UInt8) :
    (uniformToKBytes h b).bytes.toList = List.replicate (2 ^ h) b := by
  simp only [uniformToKBytes]
  split_ifs with h0
  · subst h0; exact KBytes.toList_zeros (2 ^ h)
  · exact _uniformToKBytesNz_toList h b

/-- `p.toKBytesPage.bytes.toList = p.toList`. The KBytesPage encoder is a lossless extension of
the list encoder: the underlying byte tree holds exactly the same bytes. -/
theorem toKBytesPage_toList : ∀ {h : Nat} (p : Page h),
    p.toKBytesPage.bytes.toList = p.toList
  | _, .uniform b => uniformToKBytes_toList _ b
  | h + 1, .branch l r => by
      simp only [Page.toKBytesPage, KBytes.toList_append,
                 toKBytesPage_toList l, toKBytesPage_toList r, Page.toList]

/-! ## KBytesPage encoder: readFin -/

/-- `UInt8.ofNat (p.toKBytesPage.bytes.byte i.val) = p.readFin i`. The byte tree read matches
`readFin` at every index. -/
theorem toKBytesPage_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    UInt8.ofNat (p.toKBytesPage.bytes.byte i.val) = p.readFin i := by
  have hwf := p.toKBytesPage.bytes_wf
  have hlt : i.val < p.toKBytesPage.bytes.len := p.toKBytesPage.index_lt i
  have key : p.toKBytesPage.bytes.get? i.val = some (p.readFin i) := by
    rw [KBytes.get?_eq _ hwf, toKBytesPage_toList, toList_getElem? p i.val i.isLt]
    simp [Page.readFin]
  have hget : p.toKBytesPage.bytes.get? i.val =
      some (UInt8.ofNat (p.toKBytesPage.bytes.byte i.val)) := by
    simp [KBytes.get?, hlt]
  rw [hget] at key
  exact Option.some.inj key

/-! ## KBytesPage decoder: toPage -/

/-- `KBytesPage.toPage k` reads `UInt8.ofNat (k.bytes.byte i.val)` at every index.
Uses the fully-qualified name to avoid dot-notation resolving to `Silmaril.KBytesPage.toPage`
(which doesn't exist); `toPage` is defined in `Silmaril.Machine.Page.KBytesPage`. -/
theorem toPage_readFin {h : Nat} (k : KBytesPage (2 ^ h)) (i : Fin (2 ^ h)) :
    (Silmaril.Machine.Page.KBytesPage.toPage k).readFin i = UInt8.ofNat (k.bytes.byte i.val) :=
  ofFun_readFin _ i

/-! ## Encoder/decoder roundtrips -/

/-- `KBytesPage.toPage (p.toKBytesPage)` read at `i` equals `p.readFin i`.
enc→dec: Page → KBytesPage → Page preserves every byte. -/
theorem toPage_toKBytesPage_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    (Silmaril.Machine.Page.KBytesPage.toPage p.toKBytesPage).readFin i = p.readFin i := by
  rw [toPage_readFin, toKBytesPage_readFin]

/-- `UInt8.ofNat ((KBytesPage.toPage k).toKBytesPage.bytes.byte i.val) = UInt8.ofNat (k.bytes.byte i.val)`.
dec→enc: KBytesPage → Page → KBytesPage preserves every byte denotationally. -/
theorem toKBytesPage_toPage_readFin {h : Nat} (k : KBytesPage (2 ^ h)) (i : Fin (2 ^ h)) :
    UInt8.ofNat ((Silmaril.Machine.Page.KBytesPage.toPage k).toKBytesPage.bytes.byte i.val) =
    UInt8.ofNat (k.bytes.byte i.val) :=
  (toKBytesPage_readFin _ i).trans (toPage_readFin k i)

end Silmaril.Proofs.Machine.Page.Bytes

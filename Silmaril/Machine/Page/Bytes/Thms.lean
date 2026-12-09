module

public import Silmaril.Machine.Page.Bytes.Defs
public import Silmaril.Machine.Page.PageLike
import Silmaril.Proofs.Machine.Page.Bytes

/-! # Page byte materializers: theorem header

Public theorems re-exported from `Silmaril.Proofs.Machine.Page.Bytes`.
See that file for proofs.  See `Silmaril.Machine.Page.Bytes.Defs` for the
definitions.

## BytesLike adapter

* `Page.bytesLike h` — the named `BytesLike (Page h)` adapter from `PageLike`.
  Not a global instance; bring it into scope with `local instance`.

## List encoder/decoder laws

* `toList_length` — `p.toList.length = 2^h`.
* `toList_readFin` — `p.toList[i.val] = p.readFin i` (exact index).
* `ofList_readFin` — `(Page.ofList l hl).readFin i = l[i.val]`.
* `toList_ofList` — `(Page.ofList l hl).toList = l` (decode-after-encode = id).

## ByteArray encoder/decoder laws

* `toByteArray_size` — `(p.toByteArray).size = 2^h`.
* `toByteArray_readFin` — `(p.toByteArray)[i.val] = p.readFin i`.
* `ofByteArray_readFin` — `(Page.ofByteArray a ha).readFin i = a[i.val]`.

## KBytesPage encoder/decoder laws

* `toKBytesPage_toList` — `p.toKBytesPage.bytes.toList = p.toList`.
* `toKBytesPage_readFin` — `UInt8.ofNat (p.toKBytesPage.bytes.byte i.val) = p.readFin i`.
* `toPage_readFin` — `(KBytesPage.toPage k).readFin i = UInt8.ofNat (k.bytes.byte i.val)`.
* `toPage_toKBytesPage_readFin` — enc→dec: `(KBytesPage.toPage p.toKBytesPage).readFin i = p.readFin i`.
* `toKBytesPage_toPage_readFin` — dec→enc: `UInt8.ofNat ((KBytesPage.toPage k).toKBytesPage.bytes.byte i.val) = UInt8.ofNat (k.bytes.byte i.val)`.
-/

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril Silmaril.Proofs.Machine.Page.Bytes

set_option linter.dupNamespace false

/-! ## BytesLike adapter (re-exported from `PageLike`) -/

-- `Page.bytesLike h` is already exported by `Silmaril.Machine.Page.PageLike`
-- via the `public import` above.

/-! ## List encoder/decoder -/

/-- `p.toList` has exactly `2^h` bytes. -/
theorem Page.toList_length {h : Nat} (p : Page h) : p.toList.length = 2 ^ h :=
  Silmaril.Proofs.Machine.Page.Bytes.toList_length p

/-- `p.toList[i.val] = p.readFin i`. The list encoder and `readFin` agree at every index. -/
theorem Page.toList_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    p.toList[i.val]'(Nat.lt_of_lt_of_eq i.isLt (Page.toList_length p).symm) = p.readFin i :=
  Silmaril.Proofs.Machine.Page.Bytes.toList_readFin p i

/-- `(Page.ofList l hl).readFin i = l[i.val]`. Decoding reads the original byte. -/
theorem Page.ofList_readFin {h : Nat} (l : List UInt8) (hl : l.length = 2 ^ h) (i : Fin (2 ^ h)) :
    (Page.ofList l hl).readFin i = l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm) :=
  Silmaril.Proofs.Machine.Page.Bytes.ofList_readFin l hl i

/-- `(Page.ofList l hl).toList = l`. Decoding the list encoding is the identity. -/
theorem Page.toList_ofList {h : Nat} (l : List UInt8) (hl : l.length = 2 ^ h) :
    (Page.ofList l hl).toList = l :=
  Silmaril.Proofs.Machine.Page.Bytes.toList_ofList l hl

/-! ## ByteArray encoder/decoder -/

/-- `(Page.ofByteArray a ha).readFin i = a[i.val]`. Decoding reads the original byte. -/
theorem Page.ofByteArray_readFin {h : Nat} (a : ByteArray) (ha : a.size = 2 ^ h) (i : Fin (2 ^ h)) :
    (Page.ofByteArray a ha).readFin i = a[i.val]'(Nat.lt_of_lt_of_eq i.isLt ha.symm) :=
  Silmaril.Proofs.Machine.Page.Bytes.ofByteArray_readFin a ha i

/-- `(p.toByteArray).size = 2^h`. -/
theorem Page.toByteArray_size {h : Nat} (p : Page h) : p.toByteArray.size = 2 ^ h :=
  Silmaril.Proofs.Machine.Page.Bytes.toByteArray_size p

/-- `(p.toByteArray)[i.val] = p.readFin i`. The byte array and `readFin` agree at every index. -/
theorem Page.toByteArray_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    p.toByteArray[i.val]'(Nat.lt_of_lt_of_eq i.isLt (Page.toByteArray_size p).symm) =
    p.readFin i :=
  Silmaril.Proofs.Machine.Page.Bytes.toByteArray_readFin p i

/-! ## KBytesPage encoder/decoder -/

/-- `p.toKBytesPage.bytes.toList = p.toList`. The KBytesPage encoder is a lossless extension of
the list encoder. -/
theorem Page.toKBytesPage_toList {h : Nat} (p : Page h) :
    p.toKBytesPage.bytes.toList = p.toList :=
  Silmaril.Proofs.Machine.Page.Bytes.toKBytesPage_toList p

/-- `UInt8.ofNat (p.toKBytesPage.bytes.byte i.val) = p.readFin i`. The byte tree read matches
`readFin` at every index. -/
theorem Page.toKBytesPage_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    UInt8.ofNat (p.toKBytesPage.bytes.byte i.val) = p.readFin i :=
  Silmaril.Proofs.Machine.Page.Bytes.toKBytesPage_readFin p i

/-- `KBytesPage.toPage k` reads `UInt8.ofNat (k.bytes.byte i.val)` at index `i`. The KBytesPage
decoder reads from the byte tree via `Page.ofFun`. -/
theorem KBytesPage.toPage_readFin {h : Nat} (k : KBytesPage (2 ^ h)) (i : Fin (2 ^ h)) :
    (KBytesPage.toPage k).readFin i = UInt8.ofNat (k.bytes.byte i.val) :=
  Silmaril.Proofs.Machine.Page.Bytes.toPage_readFin k i

/-- `KBytesPage.toPage (p.toKBytesPage)` reads `p.readFin i` at every index.
enc→dec: Page → KBytesPage → Page preserves every byte exactly. -/
theorem Page.toPage_toKBytesPage_readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) :
    (KBytesPage.toPage p.toKBytesPage).readFin i = p.readFin i :=
  Silmaril.Proofs.Machine.Page.Bytes.toPage_toKBytesPage_readFin p i

/-- dec→enc: `KBytesPage → Page → KBytesPage` preserves every byte denotationally.
`UInt8.ofNat ((KBytesPage.toPage k).toKBytesPage.bytes.byte i.val) = UInt8.ofNat (k.bytes.byte i.val)`. -/
theorem KBytesPage.toKBytesPage_toPage_readFin {h : Nat} (k : KBytesPage (2 ^ h)) (i : Fin (2 ^ h)) :
    UInt8.ofNat ((KBytesPage.toPage k).toKBytesPage.bytes.byte i.val) =
    UInt8.ofNat (k.bytes.byte i.val) :=
  Silmaril.Proofs.Machine.Page.Bytes.toKBytesPage_toPage_readFin k i

end Silmaril.Machine.Page

module

public import Silmaril.Prelude.Paged.Defs
import Silmaril.Proofs.Prelude.Paged.Basic
import Silmaril.Proofs.Prelude.Paged.Lists

/-! # Paged bytes: theorems

`PagedBytes P` and `List UInt8` are in bijection through `ofBytes` and `toBytes`
(`toBytes_ofBytes`, `ofBytes_toBytes`). The logical size is the message length
(`length_toBytes`). The page bytes are the message followed by
`width * pageCount width size - size` zeros (`padded_eq`, `padded_ofBytes`). Page `i` of `ofBytes
bs` holds bytes `[width i, width i + width)` of `bs`, zero-padded (`bytes_pageOf`). The empty byte
string has no pages (`pageList_empty`). Proofs are in `Silmaril.Proofs.Prelude.Paged`.
-/

@[expose] public section

namespace Silmaril

universe u

theorem PageTree.length_toList {α : Type u} {n : Nat} (t : PageTree α n) : t.toList.length = n :=
  Proofs.Prelude.Paged.PageTree.length_toList t

/-- A page tree is determined by its leaves (for `n > 0` this is `LBTree.ext_leaves`). -/
theorem PageTree.ext_toList {α : Type u} {n : Nat} {a b : PageTree α n} (same : a.toList = b.toList) : a = b :=
  Proofs.Prelude.Paged.PageTree.ext_toList a b same

/-- `⌈size / width⌉` pages hold `size` bytes. -/
theorem le_mul_pageCount {width : Nat} (positive : 0 < width) (size : Nat) : size ≤ width * pageCount width size :=
  Proofs.Prelude.Paged.le_mul_ceil positive size

namespace PagedBytes

variable {P : Type u} {width : Nat} [ByteView P width]

@[ext] theorem ext {x y : PagedBytes P} (size : x.size = y.size) (pages : x.pageList = y.pageList) : x = y :=
  Proofs.Prelude.Paged.ext size pages

theorem length_pageList (x : PagedBytes P) : x.pageList.length = pageCount width x.size :=
  PageTree.length_toList x.pages

theorem length_padded (x : PagedBytes P) : x.padded.length = width * pageCount width x.size :=
  Proofs.Prelude.Paged.length_padded x

/-- The logical size is the message length. -/
theorem length_toBytes (x : PagedBytes P) : x.toBytes.length = x.size := Proofs.Prelude.Paged.length_toBytes x

/-- The page bytes are the message followed by zeros. -/
theorem padded_eq (x : PagedBytes P) :
    x.padded = x.toBytes ++ List.replicate (width * pageCount width x.size - x.size) 0 :=
  Proofs.Prelude.Paged.padded_eq x

@[simp] theorem size_ofBytes (bs : List UInt8) : (ofBytes bs : PagedBytes P).size = bs.length := rfl

@[simp] theorem toBytes_ofBytes (bs : List UInt8) : (ofBytes bs : PagedBytes P).toBytes = bs :=
  Proofs.Prelude.Paged.toBytes_ofBytes bs

@[simp] theorem ofBytes_toBytes (x : PagedBytes P) : ofBytes x.toBytes = x := Proofs.Prelude.Paged.ofBytes_toBytes x

theorem toBytes_injective : Function.Injective (toBytes (P := P)) := fun x y h => by
  rw [← ofBytes_toBytes x, h, ofBytes_toBytes]

theorem pageList_ofBytes (bs : List UInt8) :
    (ofBytes bs : PagedBytes P).pageList = (List.range (pageCount width bs.length)).map (pageOf bs) :=
  Proofs.Prelude.Paged.pageList_ofBytes bs

theorem padded_ofBytes (bs : List UInt8) :
    (ofBytes bs : PagedBytes P).padded = bs ++ List.replicate (width * pageCount width bs.length - bs.length) 0 :=
  Proofs.Prelude.Paged.padded_ofBytes bs

/-- Page `i` of a byte list: its bytes `[width i, width i + width)`, then zeros. -/
theorem bytes_pageOf (bs : List UInt8) (i : Nat) :
    ByteView.bytes (pageOf (P := P) bs i) = padTo width ((bs.drop (width * i)).take width) :=
  ByteView.bytes_ofBytes _ (by simp [padTo]; omega)

/-- The empty byte string has no pages. -/
theorem pageList_empty : (empty : PagedBytes P).pageList = [] := by
  rw [empty, pageList_ofBytes]; simp [pageCount, Nat.div_eq_of_lt (Nat.sub_lt (ByteView.width_pos P) Nat.one_pos)]

@[simp] theorem toBytes_empty : (empty : PagedBytes P).toBytes = [] := toBytes_ofBytes []

end PagedBytes

end Silmaril
